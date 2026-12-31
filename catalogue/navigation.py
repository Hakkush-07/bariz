"""Build direct library links and keep directory views aligned with their paths."""

from flask import url_for

from . import browse, parents
from .names import SECTIONS, SUBSERIES
from .paths import DIRECTORIES


def section_url(key, *, shortlist=False):
    path = SECTIONS.get(key, key)
    if shortlist:
        path += "-shortlist"
    return url_for("library", path=path)


def paper_url(entry, *, anchor=None):
    return url_for("library", path=entry["path"] or entry["id"], _anchor=anchor,
                   view="contest" if not entry["path"] and entry["shared_id"] else None)


def problem_url(key, path, slug, *, paper=None, position=None, practice=None):
    if path and slug:
        return url_for("library", path=f"{path}/{slug}", practice=practice)
    return url_for("library", path=key, paper=paper, position=position, practice=practice)


def result_url(result, practice):
    source = result["sources"][0] if result["sources"] else None
    return problem_url(result["id"], source and source["path"], source and source["slug"],
                       paper=result["paper"], position=result["position"], practice=1 if practice else None)


def _series_title(path, title):
    return SUBSERIES[path][1] if path in SUBSERIES else title


def directory(db, page, kind, title, entries):
    """Merge shared listings and filter round-specific links on the server."""
    if kind == "country":
        # Two sources can feed a single series, e.g. the two Thai TSTST folders.
        seen = set()
        unique = []
        for item in entries:
            name = SECTIONS.get(item["id"], item["id"])
            if name not in seen:
                seen.add(name)
                unique.append(item)
        return title, unique, []
    if kind != "folder":
        return title, entries, []
    ids = DIRECTORIES.get(page.path, [page.key])
    if len(ids) > 1:
        merged = {row["id"]: row for key in ids for row in browse(db, key)[2]}
        entries = sorted(merged.values(), key=lambda row: row["title"][:4], reverse=True)
    # A split folder still has a combined index, e.g. /ukraine/kyiv. A mixed
    # shortlist has a dedicated link beside the main competition on the site.
    views = [(path, label) for path, (key, label) in SUBSERIES.items() if key in ids and path != page.path]
    if page.path in SUBSERIES:
        entries = [e for e in entries if e["path"] and e["path"].rpartition("/")[0] == page.path]
    elif page.path in ("rmm", "cono-sur", "igmo"):
        entries = [e for e in entries if not e["path"] or e["path"].rpartition("/")[0] == page.path]
    if page.path in SUBSERIES:
        views.insert(0, (SECTIONS[page.key], title))
    return _series_title(page.path, title), entries, views


def breadcrumbs(db, page):
    """Use the paper's actual series, even when several countries link to it."""
    if page.kind == "directory":
        return parents(db, page.key)
    series = page.path.rpartition("/")[0]
    if series not in DIRECTORIES:
        return parents(db, page.key, contest=True)
    keys = DIRECTORIES[series]
    folder = keys[0]
    title = db.execute("SELECT title FROM sections WHERE id=?", (folder,)).fetchone()[0]
    trail = parents(db, folder)
    if "/" not in series:
        # International contests sometimes have another parent under a country.
        direct = db.execute("""
            SELECT s.id, s.title FROM links l JOIN sections s ON s.id=l.parent_id
            WHERE l.child_id=? AND s.id IN ('c14', 'c100')
        """, (folder,)).fetchone()
        if direct:
            trail = [direct]
    return [*trail, {"id": folder, "path": series, "title": _series_title(series, title)}]
