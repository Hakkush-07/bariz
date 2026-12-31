"""Generate the address index offline and resolve both public paths and old bookmarks."""

from collections import defaultdict
from dataclasses import dataclass
from itertools import groupby

from .labels import problem_names
from .names import PAPERS, SECTIONS, SUBSERIES

# Case matters. In particular, /ISL is the original link to Iceland.
SHORTCUTS = {"isl": "imo-shortlist", "usamo": "usa/mo"}

DIRECTORIES = defaultdict(list)
for key, path in SECTIONS.items():
    DIRECTORIES[path].append(key)
for path, (key, _) in SUBSERIES.items():
    DIRECTORIES[path].append(key)


def index_paths(db):
    """Index only the working copy. Unmapped entries remain accessible by ID."""
    db.execute("ALTER TABLE contests ADD COLUMN path TEXT")
    db.execute("ALTER TABLE contest_entries ADD COLUMN slug TEXT")
    paths = {}
    owners = {}
    for key, folder, year in db.execute("""
        SELECT DISTINCT c.id, l.parent_id, v.year FROM contests c
        JOIN links l ON l.child_id=c.id JOIN sections s ON s.id=l.parent_id AND s.kind='folder'
        LEFT JOIN events v ON v.contest_id=c.id
    """):
        path = PAPERS.get(key)
        if not path and year and folder in SECTIONS:
            path = f"{SECTIONS[folder]}/{year}"
        if not path:
            continue
        if path in DIRECTORIES or (path in owners and owners[path] != key):
            raise ValueError(f"Conflicting catalogue path /{path} for {key}. Review catalogue/names.py")
        if key in paths and path != paths[key]:
            raise ValueError(f"Choose one path for {key} in catalogue/names.py")
        paths[key] = path
        owners[path] = key
    db.executemany("UPDATE contests SET path=? WHERE id=?", ((path, k) for k, path in paths.items()))
    db.execute("CREATE UNIQUE INDEX paper_path ON contests(path)")

    entries = db.execute("""
        SELECT contest_id,position,section,number,problem_id FROM contest_entries
        ORDER BY contest_id,position
    """)
    labels = []
    for key, rows in groupby(entries, key=lambda e: e["contest_id"]):
        if key in paths:
            names = problem_names(paths[key], list(rows))
            labels.extend((name, key, pos) for pos, name in names.items())
    db.executemany("UPDATE contest_entries SET slug=? WHERE contest_id=? AND position=?", labels)
    db.execute("CREATE UNIQUE INDEX problem_path ON contest_entries(contest_id,slug) WHERE slug IS NOT NULL")


@dataclass(frozen=True)
class Page:
    kind: str
    key: str
    path: str
    paper: str | None = None
    position: int | None = None


def resolve(db, path, *, paper=None, position=None, contest=False, shortlist=False):
    """A public problem path selects its exact paper entry, even for repeated posts."""
    first, sep, rest = path.partition("/")
    if first in SHORTCUTS:
        path = SHORTCUTS[first] + sep + rest
    if shortlist and path + "-shortlist" in SUBSERIES:
        path += "-shortlist"
    if path in DIRECTORIES:
        return Page("directory", DIRECTORIES[path][0], path)
    if "/" in path:
        row = db.execute("SELECT id FROM contests WHERE path=?", (path,)).fetchone()
        if row:
            return Page("contest", row[0], path)
        parent, _, slug = path.rpartition("/")
        row = db.execute("""
            SELECT e.problem_id, c.id, e.position FROM contests c
            JOIN contest_entries e ON e.contest_id=c.id
            WHERE c.path=? AND e.slug=?
        """, (parent, slug)).fetchone()
        return Page("problem", row[0], path, row[1], row[2]) if row else None

    alias = db.execute("SELECT target, paper FROM aliases WHERE id=?", (path,)).fetchone()
    if alias:
        path, paper = alias["target"], alias["paper"] or paper
    if not contest and db.execute("SELECT 1 FROM sections WHERE id=?", (path,)).fetchone():
        name = SECTIONS.get(path, path)
        if shortlist and name + "-shortlist" in SUBSERIES:
            name += "-shortlist"
        return Page("directory", path, name)
    row = db.execute("SELECT path FROM contests WHERE id=?", (path,)).fetchone()
    if row:
        return Page("contest", path, row[0] or path)
    # Match the old page's default order. Restrict the lookup when a bookmark
    # identifies one particular appearance. Never redirect to another grade.
    row = db.execute("""
        SELECT c.id, c.path, e.position, e.slug FROM contest_entries e
        JOIN contests c ON c.id=e.contest_id
        WHERE e.problem_id=? AND (? IS NULL OR c.id=?) AND (? IS NULL OR e.position=?)
        ORDER BY c.ordinal, e.position LIMIT 1
    """, (path, paper, paper, position, position)).fetchone()
    if row:
        name = f"{row['path']}/{row['slug']}" if row["slug"] else path
        return Page("problem", path, name, row["id"], row["position"])
    if not paper and position is None and db.execute("SELECT 1 FROM problems WHERE id=?", (path,)).fetchone():
        return Page("problem", path, path)
    return None
