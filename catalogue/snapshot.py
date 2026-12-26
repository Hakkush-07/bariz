"""Read and validate the portable, unindexed Bariz catalogue."""

import lzma
import shutil
import sqlite3
from contextlib import closing, contextmanager

from . import ROOT

SNAPSHOT = ROOT / "data" / "bariz.sqlite3.xz"
SNAPSHOT_VERSION = 2


@contextmanager
def open_snapshot(source, work):
    """Unpack into a fresh temporary file. The caller publishes it only on success."""
    with lzma.open(source, "rb") as src, work.open("xb") as dst:
        shutil.copyfileobj(src, dst)
    with closing(sqlite3.connect(work)) as db:
        db.row_factory = sqlite3.Row
        db.execute("PRAGMA foreign_keys = ON")
        if db.execute("PRAGMA user_version").fetchone()[0] != SNAPSHOT_VERSION:
            raise ValueError(f"Incompatible SQLite snapshot: {source}")
        yield db


def check_integrity(db):
    if db.execute("PRAGMA quick_check").fetchone()[0] != "ok":
        raise ValueError("Catalogue failed SQLite integrity check")
    if db.execute("PRAGMA foreign_key_check").fetchone():
        raise ValueError("Catalogue contains broken foreign keys")


def insert_problem(db, key, record, authors, ordinal=None):
    source = record["source"]
    db.execute(
        """INSERT INTO problems(ordinal, id, source, source_lower, local, edited, contains_all, replies)
           VALUES (?, ?, ?, ?, ?, ?, ?, ?)""",
        (ordinal, key, source, source.lower(), record["local"], record["edited"], record["contains_all"],
         len(record["posts"]) - 1),
    )
    db.executemany(
        "INSERT INTO problem_tags VALUES (?, ?, ?, ?)",
        ((key, i, tag, tag.lower()) for i, tag in enumerate(record["tags"])),
    )
    for position, post in enumerate(record["posts"]):
        author_id = None
        if post["author"] and post["author"]["name"] is not None:
            # Some historical posts have different display names for the same account.
            author = post["author"]["id"], post["author"]["name"]
            if author not in authors:
                authors[author] = db.execute(
                    "INSERT INTO authors(aops_id, name) VALUES (?, ?)", author
                ).lastrowid
            author_id = authors[author]
        post_id = db.execute(
            """INSERT INTO posts(problem_id, position, post_number, author_id, posted_at, heading, body)
               VALUES (?, ?, ?, ?, ?, ?, ?)""",
            (key, position, post["post_number"], author_id, post["date"].get("formatted"),
             post.get("heading"), post["text"]),
        ).lastrowid
        db.executemany(
            "INSERT INTO attachments VALUES (?, ?, ?, ?)",
            ((post_id, i, a["name"], a["url"]) for i, a in enumerate(post["attachments"])),
        )
