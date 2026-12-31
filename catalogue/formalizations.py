"""Publish checked Turkish proofs, keyed by the AoPS links in their module comments."""

import hashlib
import re
import subprocess
from collections import defaultdict
from dataclasses import dataclass
from pathlib import Path

from markupsafe import Markup, escape
from pygments import highlight
from pygments.formatters import HtmlFormatter
from pygments.lexers.lean import Lean4Lexer


LEAN = Path(__file__).resolve().parents[1] / "lean"
SOURCE = re.compile(r"https://artofproblemsolving\.com/community/(c\d+h\d+p\d+)\)")
AUTHOR = re.compile(r"https://hakan-karakus\.com/problems#[a-z0-9-]+")
FIGURE = re.compile(r"!\[([^\]]+)\]\((?:\.\./){4}static/figures/([\w-]+\.png)\)")


@dataclass(frozen=True)
class Proof:
    filename: str
    source: str
    solution: str
    author_url: str | None
    restatement: str

    def highlighted(self):
        # Pygments escapes every source token, including the module comment.
        return Markup(highlight(self.source, Lean4Lexer(stripnl=False), HtmlFormatter(nowrap=True)))


def _read(root, *, checking=False):
    """Take a snapshot so that the page, copy button and download always agree."""
    manifest = root / "verified.sha256"
    checked = set()
    if not checking:
        if not manifest.is_file():
            return {}, []
        checked = set(manifest.read_text(encoding="utf-8").splitlines())
    proofs, records = {}, []
    for path in sorted((root / "Bariz" / "Turkey").glob("*/P*.lean")):
        source = path.read_text(encoding="utf-8")
        digest = hashlib.sha256(source.encode()).hexdigest()
        record = f"{digest}  {path.relative_to(root).as_posix()}"
        if not checking and record not in checked:
            continue
        header = source.partition("/-!")[2].partition("-/")[0]
        intro, _, body = header.partition("\n## Solution\n")
        solution = body.partition("\n## Formalization\n")[0].strip()
        # Unwrap source lines but keep parts and proposer credits on separate paragraphs.
        metadata, _, statement = intro.partition("\n## Restatement\n")
        restatement = "\n\n".join(" ".join(p.split()) for p in re.split(r"\n\s*\n", statement.strip()))
        if not restatement:
            raise ValueError(f"{path} needs a reviewed problem statement under ## Restatement")
        ids = SOURCE.findall(metadata)
        if len(ids) != 1 or not solution or ids[0] in proofs:
            raise ValueError(f"{path} needs a unique AoPS link and a solution")
        author = AUTHOR.search(metadata)
        proofs[ids[0]] = Proof(f"{path.parent.name}-{path.name}", source, solution,
                               author.group() if author else None, restatement)
        records.append(record)
    return proofs, records


def load_proofs(root=LEAN):
    return _read(root)[0]


def turkey_progress(db, proofs):
    """Group published papers by season, keeping standalone editions separate."""
    papers = defaultdict(set)
    published = set()
    for path, key in db.execute("""
        SELECT c.path, e.problem_id FROM contests c
        JOIN contest_entries e ON e.contest_id = c.id
        WHERE c.path GLOB 'turkey/*' AND e.problem_id IS NOT NULL
    """):
        papers[path].add(key)
        if key in proofs:
            published.add(key)

    # A selection test belongs to the season that started the previous year.
    seasons = defaultdict(set)
    standalone = {"revenge": "Turkey Olympic Revenge", "akdeniz": "Akdeniz University MO"}
    covered = set()
    for path, problems in papers.items():
        series, _, year = path.rpartition("/")
        if not year.isdecimal():
            continue
        series = series.removeprefix("turkey/")
        if series in {"mo", "jmo"}:
            seasons[int(year)].update(problems)
        elif series in {"tst", "jbmo-tst", "egmo-tst"}:
            seasons[int(year) - 1].update(problems)
        elif series in standalone and problems <= published:
            covered.add(series)

    return {
        "count": len(published),
        "seasons": [f"{y}–{y + 1}" for y in sorted(seasons) if seasons[y] <= published],
        "standalone": [name for series, name in standalone.items() if series in covered],
    }


def solution_blocks(text):
    """Render the small set of Markdown conventions in the proofs without altering TeX."""
    for block in re.split(r"\n\s*\n", text):
        if block.startswith("```"):
            yield "grid", block.partition("\n")[2].removesuffix("\n```")
        elif block.startswith("### "):
            yield "heading", block[4:]
        elif figure := FIGURE.fullmatch(block):
            yield "figure", figure.groups()
        elif block.startswith("* "):
            yield "list", block[2:].split("\n* ")
        else:
            # Escape before adding the few supported inline tags. Hard wraps in
            # Lean are not paragraph breaks in the typeset proof.
            paragraph = str(escape(block.replace("\n", " ")))
            paragraph = re.sub(r"\*\*([^*]+)\*\*", r"<strong>\1</strong>", paragraph)
            paragraph = re.sub(r"\*([^*]+)\*", r"<em>\1</em>", paragraph)
            paragraph = re.sub(r"`([^`]+)`", r"<code>\1</code>", paragraph)
            yield "paragraph", Markup(paragraph)


def verify(root=LEAN):
    """Refresh the small, deployable list of exact sources only after both checks pass."""
    proofs, before = _read(root, checking=True)
    if not proofs:
        raise ValueError("No Turkish proofs found")
    subprocess.run(["lake", "build"], cwd=root, check=True)
    subprocess.run(["lake", "lean", "Check.lean"], cwd=root, check=True)
    if before != _read(root, checking=True)[1]:
        raise RuntimeError("Proof sources changed during verification. Run the checks again.")
    (root / "verified.sha256").write_text("\n".join(before) + "\n", encoding="utf-8")


if __name__ == "__main__":
    verify()
