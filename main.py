from contextlib import closing
from hashlib import sha1
from pathlib import Path
from random import choice
import re

from flask import Flask, Response, abort, redirect, render_template, request, url_for

import catalogue
from catalogue.countries import IMO_CODES
from catalogue.formalizations import load_proofs, solution_blocks, turkey_progress
from catalogue.navigation import breadcrumbs, directory, paper_url, problem_url, result_url, section_url
from catalogue.paths import resolve
from catalogue.web import discussion_id, display_statement, filter_options, search_page, sync_query

app = Flask(__name__)
app.jinja_env.filters["solution_blocks"] = solution_blocks
app.jinja_env.filters["display_statement"] = display_statement
app.jinja_env.globals.update(section_url=section_url, paper_url=paper_url, problem_url=problem_url, result_url=result_url)
app.config["CATALOGUE_DATABASE"] = catalogue.DEFAULT_DB
app.config["SEND_FILE_MAX_AGE_DEFAULT"] = 24 * 60 * 60
proofs = load_proofs()
app.config["RESTATEMENTS"] = {key: p.restatement for key, p in proofs.items() if p.restatement}

# Prepare the bundled catalogue on first use. Deployments build it once before starting workers.
catalogue.ensure_ready(catalogue.DEFAULT_DB)


# Let browsers reuse shared assets across pages without waiting for a cache
# timeout to pick up changed styles, scripts or icons after a deploy.
static_root = Path(app.static_folder)
asset_versions = {
    path.relative_to(static_root).as_posix(): sha1(path.read_bytes()).hexdigest()[:12]
    for path in static_root.rglob("*") if path.suffix in {".css", ".js", ".svg", ".ico"}
}


@app.url_defaults
def version_assets(endpoint, values):
    if endpoint == "static" and (version := asset_versions.get(values.get("filename"))):
        values.setdefault("v", version)


@app.get("/robots.txt")
def robots():
    return app.send_static_file("robots.txt")


@app.route("/")
def home():
    with closing(catalogue.connect(app.config["CATALOGUE_DATABASE"])) as db:
        counts = db.execute(
            "SELECT (SELECT count(*) FROM problems), (SELECT count(*) FROM contests)"
        ).fetchone()
        collections = catalogue.collections(db)
    return render_template("index.html", problem_count=counts[0], contest_count=counts[1],
                           collections=collections)


@app.route("/about")
def about():
    with closing(catalogue.connect(app.config["CATALOGUE_DATABASE"])) as db:
        progress = turkey_progress(db, proofs)
    return render_template("about.html", title="About", progress=progress)


@app.errorhandler(404)
def not_found(error):
    return render_template("error.html", title="Page not found", error_page=True), 404


@app.route("/search", methods=["GET", "POST"])
def search():
    return search_page(choice)


app.add_url_rule("/search/parse", view_func=sync_query, methods=["POST"])
app.add_url_rule("/search/options", view_func=filter_options)


def lean_proof(proof):
    if request.args.get("view") == "highlight":
        return proof.highlighted()
    response = Response(proof.source, mimetype="text/plain")
    response.headers.set("Content-Disposition", "attachment", filename=proof.filename)
    return response


@app.get("/<path:path>")
def library(path):
    name = path.rstrip("/")
    proof = name.endswith("/proof.lean")
    name = name.removesuffix("/proof.lean")
    shortlist = request.args.get("filter") == "Shortlist"
    position = request.args.get("position", type=int)
    if "position" in request.args and (position is None or not 0 <= position < 2**63):
        abort(404)
    with closing(catalogue.connect(app.config["CATALOGUE_DATABASE"])) as db:
        page = resolve(
            db, name, paper=request.args.get("paper") or None, position=position,
            contest=request.args.get("view") == "contest", shortlist=shortlist,
        )
        if not page or (proof and (page.kind != "problem" or page.key not in proofs)):
            abort(404)
        target = page.path + ("/proof.lean" if proof else "")
        if path != target:
            # Resolve aliases and old paper/position queries in a single redirect.
            params = {}
            if page.kind == "directory":
                if not (shortlist and page.path.endswith("-shortlist")):
                    params["filter"] = request.args.get("filter")
            elif page.kind == "problem":
                if page.path == page.key:
                    params.update(paper=page.paper, position=page.position)
                if request.args.get("practice") == "1":
                    params["practice"] = 1
                if proof and request.args.get("view") == "highlight":
                    params["view"] = "highlight"
            return redirect(url_for("library", path=target, **params), code=301)
        if proof:
            return lean_proof(proofs[page.key])
        if page.kind != "problem":
            data = catalogue.browse(db, page.key, prefer_contest=page.kind == "contest")
            if not data:
                abort(404)
            kind, title, children = data
            title, children, views = directory(db, page, kind, title, children)
            reference = db.execute("SELECT * FROM paper_sources WHERE contest_id=?", (page.key,)).fetchone()
            grades = db.execute("SELECT grade, page FROM paper_grades WHERE contest_id=? ORDER BY grade",
                                (page.key,)).fetchall() if reference else []
            return render_template(
                "contest.html" if kind == "contest" else "directory.html",
                aops_id=page.key, path=page.path, title=title, kind=kind, entries=children, views=views,
                imo_codes=IMO_CODES, reference=reference, grades=grades, parents=breadcrumbs(db, page),
            )
        aops_id = page.key
        problem = catalogue.statement(db, aops_id)
        if not problem:
            abort(404)
        appearances = catalogue.appearances(db, aops_id)
        paper = page.paper
        if paper:
            appearances.sort(key=lambda entry: (entry["id"] != paper, entry["position"] != page.position))
        if appearances and not problem["edited"] and not problem["local"]:
            chosen = appearances[0]
            if chosen["formatted"]:
                problem["text"] = chosen["text"]
            elif chosen["id"] == paper and (chosen["paper_url"] or chosen["topic"]):
                if chosen["text"].split() != problem["text"].split():
                    problem["text"] = chosen["text"]
                    # The original post can illustrate a different variant.
                    problem["attachments"] = []

    topic = discussion_id(problem, appearances[0]["topic"] if appearances else None)
    title = "Problem"
    if appearances:
        first = appearances[0]
        label = first["label"] or ""
        if label.isdigit():
            label = "Problem " + label
        # Paper headings can include TeX spacing and a second line with the time limit.
        section = (first["section"] or "").strip().partition("\n")[0]
        section = re.sub(r"\$(?:\\quad|\\hspace\{[^}]*\}|\s*)\$", " ", section).strip(" -")
        repeated = any(entry["id"] == first["id"] for entry in appearances[1:])
        # Some papers restart numbering each day or round.
        show_section = first["label_reused"] or first["topic"] or repeated
        detail = section if section.startswith("Grade") or (show_section and len(section) <= 45) else ""
        title = " · ".join(part for part in (first["contest"], detail, label) if part)
    return render_template(
        "problem.html", aops_id=aops_id, path=page.path, title=title, problem=problem, topic=topic, proof=proofs.get(aops_id),
        appearances=appearances,
    )


def asy_image(code):
    # Use the archived AoPS image convention. No Asymptote code runs on Bariz.
    key = sha1(code.encode("utf-8")).hexdigest()
    return f"https://latex.artofproblemsolving.com/{key[0]}/{key[1]}/{key[2]}/{key}.png"


@app.template_filter()
def post_blocks(text):
    """Keep hidden hints and diagrams separate from the surrounding typeset text."""
    if not text:
        return
    start = 0
    for match in re.finditer(r"\[(hide|asy)\](.*?)\[/\1\]", text, re.S | re.I):
        before = text[start:match.start()]
        body = match[2]
        if match[1].lower() == "hide":
            prefix, _, heading = before.rpartition("\n")
            if not heading.strip() or len(heading) > 80:
                prefix, heading = before, "Reveal hidden text"
            if prefix.strip():
                yield "text", prefix
            yield "hide", (heading, post_blocks(body))
        else:
            if before.strip():
                yield "text", before
            compact = "\n".join(line.strip() for line in body.split("\n"))
            compact = compact.replace("\t", "").replace("        ", "").replace("    ", "").replace("  ", " ")
            yield "asy", (asy_image(body), asy_image(compact), body)
        start = match.end()
    if text[start:].strip():
        yield "text", text[start:]
