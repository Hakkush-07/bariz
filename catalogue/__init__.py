"""Read-only access to the Bariz catalogue built by python -m catalogue.build."""

import os
import sqlite3
from pathlib import Path

from . import international
from .filters import event_filter

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_DB = Path(os.environ.get("BARIZ_DB", ROOT / "instance" / "bariz.sqlite3"))
SCHEMA_VERSION = 13


def ensure_ready(path):
    """Refresh a generated local snapshot once when the schema changes."""
    if path.exists():
        db = connect(path)
        try:
            version = db.execute("PRAGMA user_version").fetchone()[0]
            if version == SCHEMA_VERSION:
                return
        finally:
            db.close()
        if path != ROOT / "instance" / "bariz.sqlite3" or version > SCHEMA_VERSION:
            raise RuntimeError(f"Catalogue schema changed. Rebuild {path} with python -m catalogue.build")
    from .build import build
    build(database=path)


def connect(path=DEFAULT_DB):
    db = sqlite3.connect(Path(path).resolve().as_uri() + "?mode=ro", uri=True)
    db.row_factory = sqlite3.Row
    # SQLite's built-in lower() only handles ASCII. Use the same folding as the importer.
    db.create_function("py_lower", 1, str.lower, deterministic=True)
    return db


def collections(db):
    """Link directly to Turkey on the homepage without changing its place in the archive."""
    groups = []
    for key, symbol, unit in [
        ("c16", "national", "countries and regions"),
        ("c14", "international", "competitions"),
        ("c3203", "turkey", "competitions"),
        ("c100", "other", "competitions"),
    ]:
        section = db.execute("""
            SELECT title, (SELECT count(DISTINCT child_id) FROM links WHERE parent_id = s.id) AS total
            FROM sections s WHERE id = ?
        """, (key,)).fetchone()
        if not section:
            continue
        count = len(international.competitions(db)) if key == "c14" else section["total"]
        groups.append({
            "id": key, "symbol": symbol,
            "title": "Turkey Problems" if key == "c3203" else section["title"],
            "count": count, "unit": unit.removesuffix("s") if count == 1 else unit,
        })
    return groups


def parents(db, key, *, contest=False):
    """Use one consistent path for pages listed in several directories."""
    path, seen = [], {key}
    while True:
        parent = db.execute(
            """SELECT s.id, s.title FROM links l JOIN sections s ON s.id = l.parent_id
               WHERE l.child_id = ? AND (s.kind = 'folder') = ?
               ORDER BY s.id LIMIT 1""", (key, contest)
        ).fetchone()
        if not parent or parent["id"] in seen:
            return path[::-1]
        path.append(parent)
        key = parent["id"]
        contest = False
        seen.add(key)


def appearances(db, key):
    return db.execute(
        """SELECT c.id, c.path, c.title AS contest, e.section, e.label, e.topic, e.position, e.text, e.formatted,
                  EXISTS (SELECT 1 FROM contest_entries other
                          WHERE other.contest_id=e.contest_id AND other.label IS e.label
                            AND other.problem_id IS NOT NULL AND other.section IS NOT e.section) AS label_reused,
                  s.id IS NOT NULL AS shared_id,
                  coalesce(r.url || '#page=' || g.page, r.url) AS paper_url
           FROM contest_entries e
           JOIN contests c ON c.id = e.contest_id
           LEFT JOIN sections s ON s.id = c.id
           LEFT JOIN paper_sources r ON r.contest_id = c.id
           LEFT JOIN paper_grades g ON g.contest_id=c.id AND e.section='Grade level ' || g.grade
           WHERE e.problem_id = ?
           ORDER BY c.ordinal, e.position""", (key,)
    ).fetchall()


def _countries(db):
    """Count each archived paper and problem once per directory, even across series."""
    return db.execute("""
        SELECT country.child_id AS id, country.title,
               count(DISTINCT c.id) AS contests, count(DISTINCT p.id) AS problems
        FROM links country
        LEFT JOIN links series ON series.parent_id = country.child_id
        LEFT JOIN links paper ON paper.parent_id = series.child_id
        LEFT JOIN contests c ON c.id = paper.child_id
        LEFT JOIN contest_entries e ON e.contest_id = c.id
        LEFT JOIN problems p ON p.id = e.problem_id
        WHERE country.parent_id = 'c16'
        GROUP BY country.position ORDER BY country.title
    """).fetchall()


def browse(db, key, *, prefer_contest=False):
    # An AoPS folder can have the same ID as a paper, e.g. c1199460.
    section = None if prefer_contest else db.execute(
        "SELECT * FROM sections WHERE id = ?", (key,)
    ).fetchone()
    if section:
        if key == "c16":
            return section["kind"], section["title"], _countries(db)
        if key == "c14":
            return section["kind"], section["title"], international.competitions(db)
        children = db.execute(
            """SELECT l.child_id AS id, l.title, c.path, l.position < 0 AS added,
                      ? = 'folder' AND c.id IS NULL AS missing,
                      s.id IS NOT NULL AND c.id IS NOT NULL AS shared_id
               FROM links l LEFT JOIN contests c ON c.id = l.child_id
               LEFT JOIN sections s ON s.id = l.child_id
               WHERE l.parent_id = ? ORDER BY l.position""",
            (section["kind"], key),
        ).fetchall()
        if section["kind"] == "collection":
            children.sort(key=lambda child: child["title"])
        elif section["kind"] == "folder" and all(c["title"][:4].isdigit() for c in children):
            # Interleave backfilled years without changing round order.
            added = [c["title"][:4] for c in children if c["added"]]
            original = [c["title"][:4] for c in children if not c["added"]]
            if added != sorted(added, reverse=True) or (added and original and min(added) < max(original)):
                children.sort(key=lambda child: child["title"][:4], reverse=True)
        return section["kind"], section["title"], children

    contest = db.execute("SELECT title FROM contests WHERE id = ?", (key,)).fetchone()
    if contest:
        entries = db.execute(
            """SELECT p.id, e.position, e.section, e.label, e.topic, e.slug,
                      e.problem_id IS NOT NULL AND p.id IS NULL AS missing,
                      EXISTS (SELECT 1 FROM contest_entries other WHERE other.problem_id=e.problem_id
                              AND other.contest_id=e.contest_id AND other.position<>e.position) AS repeated,
                      e.slug IS NULL AND EXISTS (
                          SELECT 1 FROM contest_entries other WHERE other.problem_id=e.problem_id
                          AND other.contest_id<>e.contest_id
                      ) AS cross_listed,
                      CASE WHEN p.edited THEN s.body ELSE e.text END AS text
               FROM contest_entries e
               LEFT JOIN problems p ON p.id = e.problem_id
               LEFT JOIN posts s ON s.problem_id = p.id AND s.position = 0
               WHERE e.contest_id = ? ORDER BY e.position""",
            (key,),
        ).fetchall()
        entries = {row["position"]: {**row, "figures": []} for row in entries}
        for figure in db.execute("""
                SELECT e.position, f.url, f.asset, f.alt FROM contest_entries e JOIN paper_figures f ON f.problem_id=e.problem_id
                WHERE e.contest_id=? ORDER BY e.position, f.position""", (key,)):
            entries[figure["position"]]["figures"].append(figure)
        return "contest", contest["title"], list(entries.values())
    return None


def tags(db, key):
    return [r[0] for r in db.execute(
        "SELECT name FROM problem_tags WHERE problem_id = ? ORDER BY position", (key,)
    )]


def problem(db, key):
    """Reconstruct the full archive record for offline editorial changes."""
    record = db.execute("SELECT * FROM problems WHERE id = ?", (key,)).fetchone()
    if not record:
        return None
    posts = []
    for row in db.execute(
        """SELECT p.*, a.aops_id, a.name FROM posts p
           LEFT JOIN authors a ON a.id = p.author_id
           WHERE p.problem_id = ? ORDER BY p.position""",
        (key,),
    ):
        posts.append({
            "post_number": row["post_number"],
            "author": {"id": row["aops_id"], "name": row["name"]},
            "date": {"formatted": row["posted_at"]},
            "heading": row["heading"],
            "text": row["body"],
            "attachments": [],
        })
    for row in db.execute(
        """SELECT p.position, a.name, a.url FROM attachments a
           JOIN posts p ON p.id = a.post_id WHERE p.problem_id = ?
           ORDER BY p.position, a.position""",
        (key,),
    ):
        posts[row["position"]]["attachments"].append(row)
    return {**record, "tags": tags(db, key), "posts": posts}


def statement(db, key):
    """Load the statement and its illustrations. Replies stay in the search index."""
    record = db.execute("""
        SELECT p.id, p.local, p.edited, s.body AS text, s.id AS statement_id
        FROM problems p JOIN posts s ON s.problem_id = p.id AND s.position = 0
        WHERE p.id = ?
    """, (key,)).fetchone()
    if not record:
        return None
    attachments = db.execute(
        "SELECT name, url FROM attachments WHERE post_id=? ORDER BY position",
        (record["statement_id"],),
    ).fetchall()
    figures = db.execute(
        "SELECT url, asset, alt FROM paper_figures WHERE problem_id=? ORDER BY position", (key,)
    ).fetchall()
    return {**record, "attachments": attachments, "figures": figures}


def summaries(db, keys, query=None):
    """Fetch only the visible page, in the order returned by search."""
    if not keys:
        return []
    params = ",".join("?" for _ in keys)
    statements = db.execute(
        f"""SELECT p.id, p.source, p.local, s.body AS text FROM problems p
            JOIN posts s ON s.problem_id = p.id AND s.position = 0
            WHERE p.id IN ({params})""",
        keys,
    )
    results = {row["id"]: {**row, "tags": [], "sources": [], "figures": []} for row in statements}
    for figure in db.execute(
        f"""SELECT problem_id, url, asset, alt FROM paper_figures
            WHERE problem_id IN ({params}) AND asset IS NOT NULL ORDER BY problem_id, position""",
        keys,
    ):
        results[figure["problem_id"]]["figures"].append(figure)
    for key, name in db.execute(
        f"""SELECT problem_id, name FROM problem_tags WHERE problem_id IN ({params})
            ORDER BY problem_id, position""",
        keys,
    ):
        results[key]["tags"].append(name)
    filters, args = event_filter(query) if query else ("", [])
    for row in db.execute(
        f"""SELECT e.problem_id, c.id, c.path, c.title AS contest, e.section, e.label, e.number, e.position, e.text, e.slug,
                   e.topic IS NOT NULL AND NOT p.edited AND NOT p.local AS use_paper,
                   EXISTS (SELECT 1 FROM events v WHERE v.contest_id=c.id AND ({filters or '1'})) AS selected,
                   (SELECT v.competition FROM events v WHERE v.contest_id=c.id LIMIT 1) AS series
            FROM contest_entries e JOIN contests c ON c.id = e.contest_id
            JOIN problems p ON p.id=e.problem_id
            WHERE e.problem_id IN ({params}) ORDER BY c.ordinal, e.position""",
        [*args, *keys],
    ):
        results[row["problem_id"]]["sources"].append(row)
    return [results[key] for key in keys]
