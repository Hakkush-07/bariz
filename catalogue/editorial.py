"""Apply versioned Bariz edits to one imported record, without changing the archive."""

import re
import tomllib


def read_edits(directory):
    if not directory.is_dir():
        raise FileNotFoundError(f"Missing editorial directory: {directory}")
    edits = {}
    for path in sorted(directory.glob("*.toml")):
        with path.open("rb") as file:
            try:
                edits[path.stem] = tomllib.load(file)
            except tomllib.TOMLDecodeError as exc:
                raise ValueError(f"Invalid editorial file {path}: {exc}") from exc
    return edits


def _check_fields(record, allowed):
    if not isinstance(record, dict):
        raise ValueError("expected a table")
    unknown = set(record) - allowed
    if unknown:
        raise ValueError(f"unknown fields: {', '.join(sorted(unknown))}")
    for name, value in record.items():
        if name not in {"tags", "solutions", "post_number"} and not isinstance(value, str):
            raise ValueError(f"{name} must be a string")


def _post(text, author=None, heading=None):
    if not text or not text.strip():
        raise ValueError("missing statement or solution text")
    return {
        "text": text, "author": {"id": None, "name": author} if author else None,
        "heading": heading, "post_number": None, "date": {}, "attachments": [],
    }


def paper_statement(source, text):
    """A captured paper supplies a statement, but no forum author, post number or replies."""
    return {
        "source": source, "local": False, "edited": False, "contains_all": False,
        "tags": [], "posts": [_post(text)],
    }


def apply_edits(key, imported, edits):
    """Build a searchable edition. Pinned replies keep their original metadata."""
    local = imported is None
    allowed = {"source", "statement", "tags", "solutions"}
    _check_fields(edits, allowed | ({"author"} if local else set()))
    if local:
        if not re.fullmatch(r"bariz-[a-z0-9]+(?:-[a-z0-9]+)*", key):
            raise ValueError("no matching import. New problem IDs must begin with bariz-")
        if not edits.get("source", "").strip():
            raise ValueError("a new problem requires a source")
        statement = _post(edits.get("statement"), edits.get("author"))
        imported = {"source": "", "tags": [], "contains_all": True, "posts": [statement]}
    if not imported["posts"]:
        raise ValueError("missing statement post")
    statement, *replies = imported["posts"]
    if "statement" in edits and not local:
        if not edits["statement"].strip():
            raise ValueError("empty statement")
        statement = {**statement, "text": edits["statement"]}

    tags = edits.get("tags", imported["tags"])
    if not isinstance(tags, list) or not all(isinstance(t, str) for t in tags):
        raise ValueError("tags must be an array of strings")
    solutions = edits.get("solutions", [])
    if not isinstance(solutions, list):
        raise ValueError("use [[solutions]] for each solution")
    featured = []
    for solution in solutions:
        _check_fields(solution, {"title", "text", "author", "post_number"})
        title = solution.get("title", "Solution")
        if "post_number" in solution:
            number = solution["post_number"]
            if type(number) is not int or "text" in solution or "author" in solution:
                raise ValueError("a pinned reply accepts only a numeric post_number and title")
            matches = [p for p in replies if p["post_number"] == number]
            if len(matches) != 1:
                raise ValueError(f"missing, ambiguous or repeated reply #{number}")
            replies.remove(matches[0])
            featured.append({**matches[0], "heading": title})
        else:
            featured.append(_post(solution.get("text"), solution.get("author"), title))

    return {
        "source": edits.get("source", imported["source"]),
        "local": local, "edited": not local and "statement" in edits,
        "tags": tags, "contains_all": imported["contains_all"],
        "posts": [statement, *featured, *replies],
    }
