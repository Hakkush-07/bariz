"""Public problem presentation and bookmarkable catalogue searches."""

from contextlib import closing
from dataclasses import asdict, replace
from functools import lru_cache
from pathlib import Path
import re

from flask import current_app, jsonify, redirect, render_template, request, url_for

import catalogue
from .filters import options
from .navigation import result_url
from .query import Query, QueryError, form_values, parse
from .search import Matcher, search

PAGE_SIZE = 20
SORTS = {"relevance": "Relevance", "newest": "Newest first", "oldest": "Oldest first",
         "replies": "Most replies", "catalogue": "Catalogue order"}


def discussion_id(problem, topic=None):
    """Some restatements and individual parts share an AoPS topic."""
    key = topic or (None if problem["local"] else problem["id"])
    return key if key and re.fullmatch(r"c\d+h\d+p\d+", key) else None


def display_statement(text, entry=None, problem_id=None):
    """Keep the public wording separate from the original, searchable post."""
    if problem_id and (corrected := current_app.config["RESTATEMENTS"].get(problem_id)):
        return corrected
    if entry and entry["section"] == "competition threads" and entry["text"].strip():
        # These are round announcements with forum and contact details.
        return entry["text"].strip().splitlines()[0].capitalize() + " announcement"
    if entry and "[hide]" in text and entry["text"]:
        # A few opening posts append a solution. Only omit it when the
        # paper confirms where the question ends. Other blocks can be diagrams.
        paper = " ".join(entry["text"].split())
        opening = " ".join(text.split())
        if paper and opening.startswith(paper) and re.match(
            r"[^\[]*\bsolution\b[^\[]*\[hide\]", opening[len(paper):], re.I
        ):
            text = entry["text"]
    if "@" not in text:
        return text
    # Only remove forum corrections. A credit such as "by @name" is part of the problem.
    return re.sub(
        r"(?im)^[ \t]*(?:@below\b.*(?:\n+Quote:\n[^\n]*)?|"
        r"(?:edit: [^\n]*)?thanks(?: to)? @\w+.*)\s*\Z",
        "", text,
    ).rstrip()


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
    response = jsonify(_options(path, path.stat().st_mtime_ns))
    response.cache_control.public = True
    response.cache_control.max_age = 6 * 60 * 60
    response.add_etag()
    return response.make_conditional(request)


def _prepare_result(result):
    # Prefer the matching contest above other appearances of the same problem.
    def priority(item):
        series = (item["series"] or "").lower()
        return item["selected"], series in ("imo", "imo shortlist"), series == "imo"

    sources = result["sources"]
    sources.sort(key=priority, reverse=True)
    # One AoPS thread can represent different questions on different papers.
    # Keep the link and preview in the same context as the selected title.
    result["paper"] = sources[0]["id"] if sources else None
    result["position"] = None
    if sources and any(s["id"] == result["paper"] for s in sources[1:]):
        result["position"] = sources[0]["position"]
    if any(s["use_paper"] and s["text"] and s["text"].split() != result["text"].split() for s in sources):
        if sources[0]["use_paper"] and sources[0]["text"]:
            result["text"] = sources[0]["text"]
    # A hit in a reply belongs to the indexed thread even if this paper
    # links to a different posting of the same problem.
    result["discussion_id"] = discussion_id(result)
    result["text"] = display_statement(result["text"], sources[0] if sources else None, result["id"])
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
                    return redirect(result_url(results[0], q.practice))
                matcher.annotate(results)
            except QueryError as exc:
                error = str(exc)

    def link(number=1, **changes):
        # Tag order and case don't affect matches. Give each combination one
        # URL without rewriting what the visitor typed in the search box.
        target = replace(q, **changes)
        target.tags = sorted({tag.lower() for tag in target.tags})
        target.excluded_tags = sorted({tag.lower() for tag in target.excluded_tags})
        text = target.text() if changes or target.tags or target.excluded_tags else raw
        return url_for("search", q=text, page=number if number > 1 else None,
                       sort=order if order != "relevance" else None)

    def tag_link(name):
        return link(tags=[*q.tags, name],
                    excluded_tags=[t for t in q.excluded_tags if t.lower() != name.lower()])

    return render_template(
        "search.html", title="Problem search", raw=raw, query=asdict(q),
        submitted=submitted, error=error, total=total, size=size, results=results,
        sorts=SORTS, order=order, page=page, pages=pages, per_page=PAGE_SIZE,
        page_links=sorted({1, pages, *range(max(1, page-2), min(pages, page+2)+1)}),
        link=link, tag_link=tag_link,
    ), 400 if error else 200
