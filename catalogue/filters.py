"""Structured search uses one contest appearance for all of its constraints."""

import re


def problem_number(label):
    label = (label or "").strip().upper()
    return re.sub(r"^(?:PROBLEM|P|#)?\s*0*(?=\d)", "", label)


def options(db):
    """Counts refer to distinct problems in the whole catalogue."""
    choices = {}
    for field in ("competition", "country"):
        choices[field] = [tuple(r) for r in db.execute(f"""
            SELECT v.{field}, count(DISTINCT p.id) AS n FROM events v
            JOIN contest_entries e ON e.contest_id = v.contest_id
            JOIN problems p ON p.id = e.problem_id
            WHERE v.{field} != '' GROUP BY v.{field} COLLATE NOCASE ORDER BY n DESC, 1
        """)]
    choices["tag"] = [tuple(r) for r in db.execute("""
        SELECT name, count(DISTINCT problem_id) AS n FROM problem_tags
        GROUP BY name_lower ORDER BY n DESC, name_lower
    """)]
    return choices


def event_filter(query):
    conditions, params = [], []
    if query.contest:
        name = " ".join(query.contest.split())
        # Accept either "2019 IMO" or "IMO 2019", as well as whole series.
        reversed_year = re.sub(r"^(.+) (\d{4})$", r"\2 \1", name)
        conditions.append(
            "(v.competition = ? COLLATE NOCASE OR v.title COLLATE NOCASE IN (?, ?) "
            "OR v.contest_id = ?)"
        )
        params.extend([name, name, reversed_year, name])
    if query.country:
        conditions.append("v.country = ? COLLATE NOCASE")
        params.append("South Korea" if query.country.lower() == "korea" else query.country)
    if query.year:
        years = query.year.split("-")
        conditions.append("v.year BETWEEN ? AND ?")
        params.extend([int(years[0]), int(years[-1])])
    if query.problem:
        conditions.append("e.number = ?")
        params.append(problem_number(query.problem))
    return " AND ".join(conditions), params
