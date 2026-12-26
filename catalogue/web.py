"""HTTP adapter for shared, bookmarkable catalogue searches."""

from contextlib import closing
from dataclasses import asdict, replace
from functools import lru_cache
from pathlib import Path
import re

from flask import current_app, jsonify, redirect, render_template, request, url_for

import catalogue
from .filters import options
from .query import Query, QueryError, form_values, parse
from .search import Matcher, search

PAGE_SIZE = 20
SORTS = {"relevance": "Relevance", "newest": "Newest first", "oldest": "Oldest first",
         "replies": "Most replies", "catalogue": "Catalogue order"}


def sync_query():
    """Use the same parser for live form synchronization and submitted searches."""
    try:
        return jsonify(asdict(parse(request.form.get("q", ""))))
    except QueryError as error:
        return jsonify(error=str(error)), 400


@lru_cache(maxsize=2)
def _options(path, modified):
    with closing(catalogue.connect(path)) as db:
        return options(db)


def filter_options():
    path = Path(current_app.config["CATALOGUE_DATABASE"])
    return jsonify(_options(path, path.stat().st_mtime_ns))


def _prepare_result(result):
    # Prefer the matching contest above other appearances of the same problem.
    def priority(item):
        series = (item["series"] or "").lower()
        return item["selected"], series in ("imo", "imo shortlist"), series == "imo"

    sources = result["sources"]
    sources.sort(key=priority, reverse=True)
    # One AoPS thread can represent different questions on different papers.
    # Keep the link and preview in the same context as the selected title.
    result["paper"] = result["position"] = None
    if any(s["paper_text"] and s["paper_text"].split() != result["text"].split() for s in sources):
        result["paper"] = sources[0]["id"]
        result["text"] = sources[0]["paper_text"] or result["text"]
        if any(s["id"] == result["paper"] for s in sources[1:]):
            result["position"] = sources[0]["position"]
    result["titles"] = []
    for item in sources:
        name = item["contest"]
        name = re.sub(r"^(\d{4}) (.+)$", r"\2 \1", name)
        number = item["number"] or ""
        if number.isdigit():
            number = "P" + number
        result["titles"].append(name + (" · " + number if number else ""))


def search_page(choose):
    args = request.form if request.method == "POST" else request.args
    clear = args.get("button") == "Clear"
    legacy = request.method == "POST" and "q" not in args and not clear
    submitted = not clear and (bool(args) or legacy)
    raw = args.get("q", "") if not clear else ""
    order = args.get("sort", "catalogue" if legacy else "relevance")
    if order not in SORTS:
        order = "relevance"
    q, error, results = Query(), None, []
    page = max(1, args.get("page", 1, type=int) or 1)
    total = pages = 0
    with closing(catalogue.connect(current_app.config["CATALOGUE_DATABASE"])) as db:
        size = db.execute("SELECT count(*) FROM problems").fetchone()[0]
        if submitted:
            try:
                if legacy:
                    q = form_values(args)
                    raw = q.text()
                else:
                    q = parse(raw)
                matcher = Matcher(q)
                keys = search(db, matcher, order)
                total = len(keys)
                pages = (total + PAGE_SIZE - 1) // PAGE_SIZE
                page = min(page, max(1, pages))
                random = total and "random" in args
                visible = [choose(keys)] if random else keys[(page-1)*PAGE_SIZE:page*PAGE_SIZE]
                results = catalogue.summaries(db, visible, q)
                for result in results:
                    _prepare_result(result)
                if random:
                    result = results[0]
                    return redirect(url_for("aops_page", aops_id=result["id"], paper=result["paper"],
                                            position=result["position"], practice=1 if q.practice else None))
                matcher.annotate(db, results)
            except QueryError as exc:
                error = str(exc)

    def link(number=1, **changes):
        text = replace(q, **changes).text() if changes else raw
        return url_for("search", q=text, page=number if number > 1 else None,
                       sort=order if order != "relevance" else None)

    def tag_link(name):
        return link(tags=list(dict.fromkeys([*q.tags, name])),
                    excluded_tags=[t for t in q.excluded_tags if t.lower() != name.lower()])

    return render_template(
        "search.html", title="Problem search", raw=raw, query=asdict(q),
        submitted=submitted, error=error, total=total, size=size, results=results,
        sorts=SORTS, order=order, page=page, pages=pages, per_page=PAGE_SIZE,
        page_links=sorted({1, pages, *range(max(1, page-2), min(pages, page+2)+1)}),
        link=link, tag_link=tag_link,
    ), 400 if error else 200
