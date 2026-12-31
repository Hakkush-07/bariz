"""Build the searchable catalogue offline from a curated SQLite snapshot."""

import argparse
import sqlite3
import tempfile
from pathlib import Path

from . import DEFAULT_DB, ROOT, SCHEMA_VERSION, problem
from .editorial import apply_edits, read_edits
from .paths import index_paths
from .snapshot import SNAPSHOT, check_integrity, insert_problem, open_snapshot


def _apply_editorial(db, edits):
    """Rewrite edited problems in the temporary copy, preserving catalogue order."""
    if not edits:
        return
    authors = {(user, name): pk for pk, user, name in db.execute("SELECT id, aops_id, name FROM authors")}
    for key, changes in edits.items():
        try:
            imported = problem(db, key)
            record = apply_edits(key, imported, changes)
            if imported:
                record["local"] = imported["local"]
                db.execute("DELETE FROM attachments WHERE post_id IN "
                           "(SELECT id FROM posts WHERE problem_id = ?)", (key,))
                db.execute("DELETE FROM posts WHERE problem_id = ?", (key,))
                db.execute("DELETE FROM problem_tags WHERE problem_id = ?", (key,))
                db.execute("DELETE FROM problems WHERE id = ?", (key,))
            insert_problem(db, key, record, authors, imported["ordinal"] if imported else None)
        except (KeyError, TypeError, ValueError, sqlite3.IntegrityError) as exc:
            raise ValueError(f"Cannot edit {key}: {exc}") from exc


def _index(db):
    index_paths(db)
    # Search uses the final text, including all editorial changes.
    db.execute("""CREATE VIRTUAL TABLE posts_fts USING fts5(
        body, content='', tokenize='trigram case_sensitive 1', detail=none, columnsize=0
    )""")
    db.create_function("py_lower", 1, str.lower, deterministic=True)
    db.execute("INSERT INTO posts_fts(rowid, body) SELECT id, py_lower(body) FROM posts")
    db.execute("INSERT INTO posts_fts(posts_fts) VALUES ('optimize')")
    db.execute("INSERT INTO posts_fts(posts_fts) VALUES ('integrity-check')")
    db.execute(f"PRAGMA user_version = {SCHEMA_VERSION}")
    db.commit()
    db.execute("VACUUM")
    check_integrity(db)


def _report(db, edits):
    return {
        "problems": db.execute("SELECT count(*) FROM problems").fetchone()[0],
        "posts": db.execute("SELECT count(*) FROM posts").fetchone()[0],
        "editorial": len(edits),
        "aliases": db.execute("SELECT count(*) FROM aliases").fetchone()[0],
        "solutions": db.execute("SELECT count(*) FROM paper_solutions").fetchone()[0],
        "reference_only": [row[0] for row in db.execute("""
            SELECT contest_id FROM paper_sources s WHERE NOT EXISTS (
                SELECT 1 FROM contest_entries e WHERE e.contest_id=s.contest_id AND e.problem_id IS NOT NULL
            ) ORDER BY contest_id""")],
        "unlinked": [row[0] for row in db.execute("""
            SELECT id FROM problems WHERE NOT local AND id NOT IN (
                SELECT e.problem_id FROM contest_entries e
                JOIN links l ON l.child_id = e.contest_id
                JOIN links f ON f.child_id = l.parent_id
                WHERE e.problem_id IS NOT NULL AND (f.parent_id IN ('c14', 'c100')
                    OR f.parent_id IN (SELECT child_id FROM links WHERE parent_id = 'c16'))
            ) ORDER BY id""")],
        "missing": [row[0] for row in db.execute("""
            SELECT problem_id FROM contest_entries WHERE problem_id IS NOT NULL
            UNION SELECT problem_id FROM paper_solutions WHERE problem_id IS NOT NULL
            EXCEPT SELECT id FROM problems ORDER BY 1""")],
        "missing_contests": [row[0] for row in db.execute(
            """SELECT DISTINCT l.child_id FROM links l
               JOIN sections s ON l.parent_id = s.id
               LEFT JOIN contests c ON l.child_id = c.id
               WHERE s.kind = 'folder' AND c.id IS NULL ORDER BY l.child_id"""
        )],
    }


def build(database=DEFAULT_DB, source=SNAPSHOT, editorial=None):
    """Replace the working database only after all checks pass."""
    database, source = Path(database), Path(source)
    if database.resolve() in {SNAPSHOT.resolve(), source.resolve()} or database.suffix == ".xz":
        raise ValueError("The working database must be separate from the source snapshot")
    if editorial is None:
        default_edits = ROOT / "editorial"
        edits = read_edits(default_edits) if default_edits.exists() else {}
    else:
        edits = read_edits(Path(editorial))
    database.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=database.parent) as temp:
        work = Path(temp) / "catalogue.sqlite3"
        with open_snapshot(source, work) as db:
            _apply_editorial(db, edits)
            _index(db)
            report = _report(db, edits)
        work.replace(database)
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, default=SNAPSHOT, help="Compressed .sqlite3.xz snapshot")
    parser.add_argument("--editorial", type=Path,
                        help="Existing TOML directory (defaults to editorial/ when present)")
    parser.add_argument("--database", type=Path, default=DEFAULT_DB)
    args = parser.parse_args()
    report = build(args.database, args.source, args.editorial)
    print(f"Built {args.database} with {report['problems']:,} problems, "
          f"{report['posts']:,} posts and {report['editorial']} editorial files.")
    print(f"Included {len(report['unlinked'])} imported problems outside the navigation tree.")
    print(f"Included {report['aliases']} legacy URLs and {report['solutions']} solution entries.")
    if report["reference_only"]:
        print("Papers with source links only:", " ".join(report["reference_only"]))
    if report["missing"]:
        print(f"Missing {len(report['missing'])} referenced problems:")
        print(" ".join(report["missing"]))
    if report["missing_contests"]:
        print("Missing contests:", " ".join(report["missing_contests"]))


if __name__ == "__main__":
    main()
