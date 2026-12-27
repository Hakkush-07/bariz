from contextlib import closing
from hashlib import sha1
from random import choice
import re

from flask import Flask, Response, abort, redirect, render_template, request, url_for

import catalogue
from catalogue.countries import IMO_CODES
from catalogue.formalizations import load_proofs, solution_blocks
from catalogue.query import quote
from catalogue.search import post_anchor
from catalogue.web import filter_options, search_page, sync_query

app = Flask(__name__)
app.jinja_env.filters["query_quote"] = quote
app.jinja_env.filters["solution_blocks"] = solution_blocks
app.config["CATALOGUE_DATABASE"] = catalogue.DEFAULT_DB
proofs = load_proofs()

# Prepare the bundled catalogue on first use. Deployments build it once before starting workers.
catalogue.ensure_ready(catalogue.DEFAULT_DB)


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
    return render_template("about.html", title="About")


@app.errorhandler(404)
def not_found(error):
    return render_template("error.html", title="Page not found", error_page=True), 404


@app.route("/search", methods=["GET", "POST"])
def search():
    return search_page(choice)


app.add_url_rule("/search/parse", view_func=sync_query, methods=["POST"])
app.add_url_rule("/search/options", view_func=filter_options)


@app.get("/<aops_id>/proof.lean")
def lean_proof(aops_id):
    proof = proofs.get(aops_id)
    if not proof:
        abort(404)
    if request.args.get("view") == "highlight":
        return proof.highlighted()
    response = Response(proof.source, mimetype="text/plain")
    response.headers.set("Content-Disposition", "attachment", filename=proof.filename)
    return response


@app.route("/<aops_id>")
def aops_page(aops_id):
    with closing(catalogue.connect(app.config["CATALOGUE_DATABASE"])) as db:
        alias = db.execute("SELECT target, paper FROM aliases WHERE id=?", (aops_id,)).fetchone()
        if alias:
            return redirect(url_for("aops_page", aops_id=alias["target"], paper=alias["paper"],
                                    practice="1" if request.args.get("practice") == "1" else None))
        page = catalogue.browse(db, aops_id, prefer_contest=request.args.get("view") == "contest")
        if page:
            kind, title, children = page
            source = db.execute("SELECT * FROM paper_sources WHERE contest_id=?", (aops_id,)).fetchone()
            grades = db.execute("SELECT grade, page FROM paper_grades WHERE contest_id=? ORDER BY grade",
                                (aops_id,)).fetchall() if source else []
            return render_template(
                "contest.html" if kind == "contest" else "directory.html",
                aops_id=aops_id, title=title, kind=kind, entries=children,
                imo_codes=IMO_CODES, reference=source, grades=grades,
                parents=catalogue.parents(db, aops_id, contest=kind == "contest"),
            )
        problem = catalogue.problem(db, aops_id)
        if not problem:
            abort(404)
        appearances = catalogue.appearances(db, aops_id)
        problem["figures"] = db.execute(
            "SELECT url, asset, alt FROM paper_figures WHERE problem_id=? ORDER BY position", (aops_id,)
        ).fetchall()
        paper = request.args.get("paper")
        if paper and any(entry["id"] == paper for entry in appearances):
            position = request.args.get("position", type=int)
            appearances.sort(key=lambda entry: (entry["id"] != paper, entry["position"] != position))
        if appearances and not problem["edited"] and not problem["local"]:
            chosen = appearances[0]
            # Formatting alone should keep the original byline and reply count.
            opening = problem["posts"][0]
            if chosen["formatted"]:
                opening["text"] = chosen["text"]
            elif chosen["id"] == paper and (chosen["paper_url"] or chosen["topic"]):
                if chosen["text"].split() != opening["text"].split():
                    problem["paper_text"] = chosen["text"]

    for position, post in enumerate(problem["posts"]):
        post["anchor"] = post_anchor(post["post_number"], position)
    title = problem["source"] or "Problem"
    if appearances:
        first = appearances[0]
        label = first["label"] or ""
        if label.isdigit():
            label = "Problem " + label
        section = first["section"] or ""
        repeated = any(entry["id"] == first["id"] for entry in appearances[1:])
        detail = section if section.startswith("Grade") or ((first["topic"] or repeated) and len(section) <= 45) else ""
        title = " · ".join(part for part in (first["contest"], detail, label) if part)
    # The source can add context (e.g. grade or round), or just reorder the title.
    source = problem["source"] or ""
    if sorted(re.findall(r"\w+", source.casefold())) == sorted(re.findall(r"\w+", title.casefold())):
        source = ""
    return render_template(
        "problem.html", aops_id=aops_id, title=title, problem=problem, proof=proofs.get(aops_id),
        appearances=appearances, source=source, practice=request.args.get("practice") == "1",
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
