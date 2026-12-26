"""Review Bariz AoPS exports and add selected papers to a new snapshot."""

import argparse
import json
import lzma
import re
import shutil
import sqlite3
import tempfile
from collections import Counter, defaultdict
from pathlib import Path

from .editorial import paper_statement
from .filters import problem_number
from .snapshot import SNAPSHOT, check_integrity, insert_problem, open_snapshot


def read_exports(paths):
    """Overlapping batches are common. Ignore folder previews and duplicate captures."""
    papers = {}
    for path in paths:
        batch = json.loads(path.read_text(encoding="utf-8"))
        if not isinstance(batch, dict) or batch.get("format") != "bariz-aops" or batch.get("version") != 1:
            raise ValueError(f"Expected a bariz-aops version 1 export: {path}")
        for paper in batch["contests"]:
            key = paper["id"]
            if paper["kind"] != "contest" or not re.fullmatch(r"c[0-9]+", key) or not paper["title"].strip():
                raise ValueError(f"Invalid paper in {path}: {key}")
            previous = papers.setdefault(key, paper)
            if any(previous[k] != paper[k] for k in ("title", "problems", "warnings", "coverage")):
                raise ValueError(f"Conflicting captures of {key}. Review the batches separately.")
    return papers


def _add_paper(db, folder, paper, position, curated):
    key, title = paper["id"], paper["title"].strip()
    if paper["warnings"] or paper["coverage"] != "rendered-rows":
        raise ValueError(f"Review the capture of {key} before importing: {paper['warnings']}")
    if db.execute("SELECT 1 FROM contests WHERE id=? OR title=? COLLATE NOCASE", (key, title)).fetchone():
        raise ValueError(f"Paper ID or title already archived: {key} {title}")
    if db.execute("SELECT 1 FROM aliases WHERE id=?", (key,)).fetchone():
        raise ValueError(f"Paper ID is a legacy redirect: {key}")
    # A shared series can appear in several national directories.
    paths = db.execute("""
        SELECT DISTINCT f.title, country.title FROM sections f
        JOIN links l ON l.child_id=f.id JOIN sections country ON country.id=l.parent_id
        WHERE f.kind='folder' AND f.id=? AND country.kind='country'
          AND (country.id IN ('c14', 'c100') OR country.id IN (SELECT child_id FROM links WHERE parent_id='c16'))
    """, (folder,)).fetchall()
    if not paths:
        raise ValueError(f"Unknown or unlisted folder: {folder}")
    db.execute("INSERT INTO contests(id,title) VALUES (?,?)", (key, title))
    db.execute("INSERT INTO links VALUES (?,?,?,?)", (folder, position, key, title))
    db.execute("INSERT INTO paper_captures VALUES (?,?,?)", (key, paper["title"], paper["capturedAt"]))
    event = " ".join(title.split())
    year = re.search(r"\b(?:18|19|20)\d{2}\b", event)
    for series, country in paths:
        db.execute("INSERT INTO events VALUES (?,?,?,?,?)", (
            key, series.strip(), country.removesuffix(" Contests"), int(year[0]) if year else None, event,
        ))
    _add_entries(db, key, title, paper["problems"], curated)


def _add_entries(db, key, title, rows, curated):
    by_thread = defaultdict(list)
    solutions = []
    slots = set()
    statements = {}
    for pos, row in enumerate(rows):
        role, label, section = row["role"], row["label"], row["section"]
        # Chrome can emit several empty lines between adjacent paragraphs.
        text = re.sub(r"\n{3,}", "\n\n", row["text"])
        topic = row["id"]
        pid = number = None
        if role in ("question", "solution"):
            match = re.fullmatch(r"(c[0-9]+h[0-9]+)p[0-9]+", topic or "")
            if not match or not text.strip():
                raise ValueError(f"Missing AoPS post or text in {key} row {pos + 1}")
            if role == "solution":
                solutions.append((pos, match[1], topic, text))
                continue
            number = problem_number(label)
            if number and (section, number) in slots:
                raise ValueError(f"Repeated question number in {key}: {section} {label}")
            slots.add((section, number))
            if statements.setdefault(topic, text) != text:
                raise ValueError(f"Multiple statements for post {topic} in {key}. Review the individual parts.")
            # Reuse a discussion only for an exact message ID or a known redirect.
            alias = db.execute("SELECT target FROM aliases WHERE id=?", (topic,)).fetchone()
            pid = alias[0] if alias else topic
            if not db.execute("SELECT 1 FROM problems WHERE id=?", (pid,)).fetchone():
                # A post may already be split into several separately numbered problems.
                if topic in curated:
                    raise ValueError(f"Post {topic} already has a curated entry. Review its wording and parts.")
                source = " · ".join(part for part in (title, section, label) if part)
                insert_problem(db, pid, paper_statement(source, text), {})
            by_thread[match[1]].append((pos, pid))
        elif (role != "heading" or topic or not (label or text.strip())
              or re.fullmatch(r"(?:missing|unavailable|cancell?ed|redacted)\.?", text.strip() or label, re.I)):
            raise ValueError(f"Review {role} in {key} row {pos + 1}")
        db.execute("""INSERT INTO contest_entries
                      (contest_id, position, section, label, number, text, problem_id, topic)
                      VALUES (?,?,?,?,?,?,?,?)""", (key, pos, section, label, number, text, pid, topic))

    if not by_thread:
        raise ValueError(f"No questions in {key}")
    for pos, thread, topic, text in solutions:
        if len(by_thread[thread]) != 1:
            raise ValueError(f"Cannot match solution {topic} to one question in {key}")
        question, pid = by_thread[thread][0]
        body = re.sub(r"^(?:Click for )?solution[:.]?(?:[ \t]*\n|$)", "", text.strip(), flags=re.I).strip()
        if not body:
            raise ValueError(f"Empty solution in {key}")
        db.execute("INSERT INTO paper_solutions VALUES (?,?,?,?,?,?)", (key, pos, question, pid, body, topic))


def import_papers(exports, additions=(), *, source=SNAPSHOT, output=None):
    """List candidates, validate a selection, or write a separate unindexed snapshot."""
    papers = read_exports(exports)
    if output:
        if not additions or not output.name.endswith(".sqlite3.xz") or output.exists():
            raise ValueError("Choose at least one paper and a new .sqlite3.xz output file")
        output.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=output.parent if output else None) as temp:
        work = Path(temp) / "catalogue.sqlite3"
        with open_snapshot(source, work) as db:
            if not additions:
                archived = {r[0] for r in db.execute("SELECT id FROM contests")}
                for key, paper in papers.items():
                    status = "archived" if key in archived else "new"
                    if paper["warnings"]:
                        status += ", review"
                    n = sum(row["role"] == "question" for row in paper["problems"])
                    print(f"{key}  {status}  {n} questions  {paper['title']}")
                return

            first = {}
            counts = Counter(folder for folder, _ in additions)
            curated = {r[0] for r in db.execute(
                "SELECT DISTINCT topic FROM contest_entries WHERE topic IS NOT NULL AND topic != problem_id"
            )}
            before = db.execute("SELECT count(*) FROM problems").fetchone()[0]
            for folder, key in additions:
                if key not in papers:
                    raise ValueError(f"No capture of {key} in these exports")
                if folder not in first:
                    start = db.execute("SELECT coalesce(min(position), 0) FROM links WHERE parent_id=?",
                                       (folder,)).fetchone()[0]
                    first[folder] = start - counts[folder]
                _add_paper(db, folder, papers[key], first[folder], curated)
                first[folder] += 1
            db.commit()
            check_integrity(db)
            created = db.execute("SELECT count(*) FROM problems").fetchone()[0] - before
        if output:
            packed = Path(temp) / output.name
            with work.open("rb") as src, lzma.open(packed, "wb") as dst:
                shutil.copyfileobj(src, dst)
            # Publish only a complete file, without overwriting an existing snapshot.
            output.hardlink_to(packed)
        result = f"Wrote {output}." if output else "Preview only. No files changed."
        print(f"Validated {len(additions)} paper(s) with {created} new problem(s). {result}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("exports", nargs="+", type=Path, help="Chrome extension JSON exports")
    parser.add_argument("--source", type=Path, default=SNAPSHOT)
    parser.add_argument("--add", action="append", default=[], metavar="FOLDER/PAPER",
                        help="Select a destination folder and paper by ID. Repeat for more papers.")
    parser.add_argument("--output", type=Path, help="Write a new .sqlite3.xz file. Default is preview only.")
    args = parser.parse_args()
    if any(not re.fullmatch(r"c[0-9]+/c[0-9]+", item) for item in args.add):
        parser.error("Use --add FOLDER/PAPER, e.g. --add c3222/c4952714")
    try:
        import_papers(args.exports, [item.split("/") for item in args.add], source=args.source, output=args.output)
    except (OSError, ValueError, KeyError, TypeError, sqlite3.Error, lzma.LZMAError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
