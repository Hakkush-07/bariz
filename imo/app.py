from __future__ import annotations

from pathlib import Path
import sqlite3
from flask import Blueprint, Flask, render_template, abort, request, redirect, url_for

BASE_DIR = Path(__file__).resolve().parent
imo_bp = Blueprint(
    "imo",
    __name__,
    template_folder=str(BASE_DIR / "templates"),
    static_folder=str(BASE_DIR / "static"),
)

TOP_NAV_ITEMS = [
    {"key": "timeline", "label": "Timeline", "endpoint": "imo.timeline"},
    {"key": "countries", "label": "Countries", "endpoint": "imo.countries"},
    {"key": "results", "label": "Results", "endpoint": "imo.results"},
    {"key": "search", "label": "Search", "endpoint": "imo.search"},
    {"key": "problems", "label": "Problems", "endpoint": "imo.problems"},
    {"key": "hall", "label": "Hall of Fame", "endpoint": "imo.hall_of_fame"},
    {"key": "about", "label": "About IMO", "endpoint": "imo.about"},
]

SIDEBAR_ITEMS = [
    {"key": "timeline", "label": "Timeline", "endpoint": "imo.timeline"},
    {"key": "countries", "label": "Countries", "endpoint": "imo.countries"},
    {"key": "results", "label": "Results", "endpoint": "imo.results"},
    {"key": "search", "label": "Search", "endpoint": "imo.search"},
    {"key": "problems", "label": "Problems", "endpoint": "imo.problems"},
    {"key": "hall", "label": "Hall of fame", "endpoint": "imo.hall_of_fame"},
    {"key": "about", "label": "About IMO", "endpoint": "imo.about"},
    {"key": "links", "label": "Links and Resources", "endpoint": "imo.resources"},
]

DB_PATH = BASE_DIR / "data" / "imo.db"


def build_nav_items(items: list[dict[str, str]]) -> list[dict[str, str]]:
    return [
        {"key": item["key"], "label": item["label"], "href": url_for(item["endpoint"])}
        for item in items
    ]


def fetch_countries() -> list[sqlite3.Row]:
    if not DB_PATH.exists():
        return []
    conn = sqlite3.connect(DB_PATH)
    conn.row_factory = sqlite3.Row
    try:
        rows = conn.execute(
            """
            SELECT code, name, contact_name, contact_email, mo_website, is_active
            FROM countries
            ORDER BY name
            """
        ).fetchall()
    finally:
        conn.close()
    return rows


def fetch_country_by_code(code: str) -> sqlite3.Row | None:
    if not DB_PATH.exists():
        return None
    conn = sqlite3.connect(DB_PATH)
    conn.row_factory = sqlite3.Row
    try:
        row = conn.execute(
            """
            SELECT code, name, contact_name, contact_email, mo_website, is_active
            FROM countries
            WHERE code = ?
            """,
            (code.upper(),),
        ).fetchone()
    finally:
        conn.close()
    return row


def fetch_country_host_years(code: str) -> list[int]:
    if not DB_PATH.exists():
        return []
    conn = sqlite3.connect(DB_PATH)
    try:
        rows = conn.execute(
            """
            SELECT year
            FROM contests
            WHERE host_country_code = ?
            ORDER BY year
            """,
            (code.upper(),),
        ).fetchall()
    finally:
        conn.close()
    return [int(r[0]) for r in rows if r[0] is not None]


def fetch_country_performance(code: str) -> dict[str, int | None]:
    if not DB_PATH.exists():
        return {
            "first_year": None,
            "participations": None,
            "gold": None,
            "silver": None,
            "bronze": None,
            "hm": None,
        }
    conn = sqlite3.connect(DB_PATH)
    conn.row_factory = sqlite3.Row
    try:
        row = conn.execute(
            """
            SELECT MIN(contest_year) AS first_year,
                   COUNT(DISTINCT contest_year) AS participations,
                   SUM(CASE WHEN award LIKE '%Gold%' THEN 1 ELSE 0 END) AS gold,
                   SUM(CASE WHEN award LIKE '%Silver%' THEN 1 ELSE 0 END) AS silver,
                   SUM(CASE WHEN award LIKE '%Bronze%' THEN 1 ELSE 0 END) AS bronze,
                   SUM(CASE WHEN award LIKE '%Honour%' OR award LIKE '%Honor%' THEN 1 ELSE 0 END) AS hm
            FROM individual_results
            WHERE country_code = ?
            """,
            (code.upper(),),
        ).fetchone()
    finally:
        conn.close()
    if row is None:
        return {
            "first_year": None,
            "participations": None,
            "gold": None,
            "silver": None,
            "bronze": None,
            "hm": None,
        }
    return {
        "first_year": row["first_year"],
        "participations": row["participations"],
        "gold": row["gold"],
        "silver": row["silver"],
        "bronze": row["bronze"],
        "hm": row["hm"],
    }


def fetch_resources() -> list[sqlite3.Row]:
    if not DB_PATH.exists():
        return []
    conn = sqlite3.connect(DB_PATH)
    conn.row_factory = sqlite3.Row
    try:
        rows = conn.execute(
            """
            SELECT title, url, description
            FROM resources
            ORDER BY title
            """
        ).fetchall()
    finally:
        conn.close()
    return rows


def fetch_timeline() -> list[sqlite3.Row]:
    if not DB_PATH.exists():
        return []
    conn = sqlite3.connect(DB_PATH)
    conn.row_factory = sqlite3.Row
    try:
        rows = conn.execute(
            """
            SELECT contest_number, year, host_country_code, host_country_name, city, date_text,
                   num_countries, num_contestants, num_contestants_male, num_contestants_female
            FROM contests
            ORDER BY year DESC
            """
        ).fetchall()
    finally:
        conn.close()
    return rows


def fetch_years_with_results() -> set[int]:
    if not DB_PATH.exists():
        return set()
    conn = sqlite3.connect(DB_PATH)
    try:
        rows = conn.execute(
            "SELECT DISTINCT contest_year FROM individual_results;"
        ).fetchall()
    finally:
        conn.close()
    return {int(row[0]) for row in rows}


def fetch_individual_results(year: int, sort_by: str = "total") -> list[sqlite3.Row]:
    if not DB_PATH.exists():
        return []
    conn = sqlite3.connect(DB_PATH)
    conn.row_factory = sqlite3.Row
    try:
        rows = conn.execute(
            """
            SELECT r.id AS result_id,
                   s.full_name,
                   s.imo_id,
                   r.country_code,
                   COALESCE(c.name, r.country_code) AS country_name,
                   r.total_score,
                   r.rank,
                   r.award,
                   MAX(CASE WHEN p.problem_number = 1 THEN p.score END) AS p1,
                   MAX(CASE WHEN p.problem_number = 2 THEN p.score END) AS p2,
                   MAX(CASE WHEN p.problem_number = 3 THEN p.score END) AS p3,
                   MAX(CASE WHEN p.problem_number = 4 THEN p.score END) AS p4,
                   MAX(CASE WHEN p.problem_number = 5 THEN p.score END) AS p5,
                   MAX(CASE WHEN p.problem_number = 6 THEN p.score END) AS p6
            FROM individual_results r
            JOIN students s ON s.id = r.student_id
            LEFT JOIN problem_scores p ON p.result_id = r.id
            LEFT JOIN countries c ON c.code = r.country_code
            WHERE r.contest_year = ?
            GROUP BY r.id
            """,
            (year,),
        ).fetchall()
    finally:
        conn.close()
    normalized_sort = sort_by if sort_by in {"total", "p1", "p2", "p3", "p4", "p5", "p6"} else "total"

    def num(value) -> int:
        return int(value) if value is not None else 0

    def key(row: sqlite3.Row) -> tuple:
        if normalized_sort == "total":
            return (-num(row["total_score"]), row["full_name"])
        return (-num(row[normalized_sort]), -num(row["total_score"]), row["full_name"])

    return sorted(rows, key=key)


def fetch_results_matrix() -> tuple[list[int], list[sqlite3.Row]]:
    if not DB_PATH.exists():
        return [], []
    conn = sqlite3.connect(DB_PATH)
    conn.row_factory = sqlite3.Row
    try:
        raw_years = [row[0] for row in conn.execute(
            "SELECT DISTINCT year FROM country_results;"
        ).fetchall()]
        if raw_years:
            max_year = max(raw_years)
            max_two = max_year % 100
            years = sorted(
                raw_years,
                key=lambda y: (0 if (y % 100) <= max_two else 1, -(y % 100)),
            )
        else:
            years = []
        rows = conn.execute(
            """
            SELECT cr.country_code,
                   c.name AS country_name,
                   cr.year,
                   cr.score
            FROM country_results cr
            LEFT JOIN countries c ON c.code = cr.country_code
            ORDER BY c.name ASC, cr.year DESC
            """
        ).fetchall()
    finally:
        conn.close()
    return years, rows


def fetch_participant(imo_id: int) -> sqlite3.Row | None:
    if not DB_PATH.exists():
        return None
    conn = sqlite3.connect(DB_PATH)
    conn.row_factory = sqlite3.Row
    try:
        row = conn.execute(
            "SELECT id, imo_id, full_name FROM students WHERE imo_id = ?;",
            (imo_id,),
        ).fetchone()
    finally:
        conn.close()
    return row


def fetch_participant_results(imo_id: int) -> list[sqlite3.Row]:
    if not DB_PATH.exists():
        return []
    conn = sqlite3.connect(DB_PATH)
    conn.row_factory = sqlite3.Row
    try:
        rows = conn.execute(
            """
            SELECT r.contest_year,
                   r.country_code,
                   COALESCE(c.name, r.country_code) AS country_name,
                   r.total_score,
                   r.rank,
                   r.award,
                   MAX(CASE WHEN p.problem_number = 1 THEN p.score END) AS p1,
                   MAX(CASE WHEN p.problem_number = 2 THEN p.score END) AS p2,
                   MAX(CASE WHEN p.problem_number = 3 THEN p.score END) AS p3,
                   MAX(CASE WHEN p.problem_number = 4 THEN p.score END) AS p4,
                   MAX(CASE WHEN p.problem_number = 5 THEN p.score END) AS p5,
                   MAX(CASE WHEN p.problem_number = 6 THEN p.score END) AS p6
            FROM students s
            JOIN individual_results r ON r.student_id = s.id
            LEFT JOIN problem_scores p ON p.result_id = r.id
            LEFT JOIN countries c ON c.code = r.country_code
            WHERE s.imo_id = ?
            GROUP BY r.id
            ORDER BY r.contest_year ASC
            """,
            (imo_id,),
        ).fetchall()
    finally:
        conn.close()
    return rows


def fetch_country_individual_results(code: str, sort_by: str = "year") -> list[dict]:
    if not DB_PATH.exists():
        return []
    conn = sqlite3.connect(DB_PATH)
    conn.row_factory = sqlite3.Row
    try:
        rows = conn.execute(
            """
            SELECT r.contest_year,
                   s.full_name,
                   s.imo_id,
                   r.total_score,
                   r.rank,
                   r.award,
                   MAX(CASE WHEN p.problem_number = 1 THEN p.score END) AS p1,
                   MAX(CASE WHEN p.problem_number = 2 THEN p.score END) AS p2,
                   MAX(CASE WHEN p.problem_number = 3 THEN p.score END) AS p3,
                   MAX(CASE WHEN p.problem_number = 4 THEN p.score END) AS p4,
                   MAX(CASE WHEN p.problem_number = 5 THEN p.score END) AS p5,
                   MAX(CASE WHEN p.problem_number = 6 THEN p.score END) AS p6
            FROM individual_results r
            JOIN students s ON s.id = r.student_id
            LEFT JOIN problem_scores p ON p.result_id = r.id
            WHERE r.country_code = ?
            GROUP BY r.id
            ORDER BY r.contest_year DESC, r.rank ASC
            """,
            (code.upper(),),
        ).fetchall()
    finally:
        conn.close()
    normalized_sort = sort_by if sort_by in {"year", "rank", "total", "p1", "p2", "p3", "p4", "p5", "p6"} else "year"

    def num(value) -> int:
        return int(value) if value is not None else 0

    def key(row: sqlite3.Row) -> tuple:
        if normalized_sort == "rank":
            return (num(row["rank"]), -num(row["total_score"]), -num(row["contest_year"]), row["full_name"])
        if normalized_sort == "total":
            return (-num(row["total_score"]), num(row["rank"]), -num(row["contest_year"]), row["full_name"])
        if normalized_sort in {"p1", "p2", "p3", "p4", "p5", "p6"}:
            return (-num(row[normalized_sort]), -num(row["total_score"]), num(row["rank"]), row["full_name"])
        # year
        return (-num(row["contest_year"]), num(row["rank"]), row["full_name"])

    ordered = sorted(rows, key=key)
    return [dict(row) for row in ordered]


def fetch_country_hall_of_fame(code: str, sort_by: str = "awards") -> list[dict]:
    if not DB_PATH.exists():
        return []
    conn = sqlite3.connect(DB_PATH)
    conn.row_factory = sqlite3.Row
    try:
        rows = conn.execute(
            """
            SELECT s.imo_id,
                   s.full_name,
                   SUM(CASE WHEN r.award LIKE '%Gold%' THEN 1 ELSE 0 END) AS gold,
                   SUM(CASE WHEN r.award LIKE '%Silver%' THEN 1 ELSE 0 END) AS silver,
                   SUM(CASE WHEN r.award LIKE '%Bronze%' THEN 1 ELSE 0 END) AS bronze,
                   SUM(CASE WHEN r.award LIKE '%Honour%' OR r.award LIKE '%Honor%' THEN 1 ELSE 0 END) AS hm,
                   COUNT(*) AS participations
            FROM individual_results r
            JOIN students s ON s.id = r.student_id
            WHERE r.country_code = ?
            GROUP BY s.id
            """,
            (code.upper(),),
        ).fetchall()
    finally:
        conn.close()
    normalized_sort = sort_by if sort_by in {"awards", "participations"} else "awards"

    def sort_key(row: sqlite3.Row) -> tuple:
        if normalized_sort == "participations":
            return (
                int(row["participations"] or 0),
                int(row["gold"] or 0),
                int(row["silver"] or 0),
                int(row["bronze"] or 0),
                int(row["hm"] or 0),
            )
        return (
            int(row["gold"] or 0),
            int(row["silver"] or 0),
            int(row["bronze"] or 0),
            int(row["hm"] or 0),
            int(row["participations"] or 0),
        )

    ordered = sorted(
        rows,
        key=lambda r: (tuple(-v for v in sort_key(r)), r["full_name"]),
    )

    ranked = []
    last_key = None
    current_rank = 0
    for idx, row in enumerate(ordered, start=1):
        key = sort_key(row)
        if last_key is None or key != last_key:
            current_rank = idx
            last_key = key
        ranked.append(
            {
                "imo_id": row["imo_id"],
                "full_name": row["full_name"],
                "gold": row["gold"],
                "silver": row["silver"],
                "bronze": row["bronze"],
                "hm": row["hm"],
                "participations": row["participations"],
                "rank": current_rank,
            }
        )
    return ranked


def fetch_country_team_year(code: str, year: int) -> list[dict]:
    if not DB_PATH.exists():
        return []
    conn = sqlite3.connect(DB_PATH)
    conn.row_factory = sqlite3.Row
    try:
        rows = conn.execute(
            """
            SELECT s.full_name,
                   s.imo_id,
                   r.total_score,
                   r.rank,
                   r.award,
                   MAX(CASE WHEN p.problem_number = 1 THEN p.score END) AS p1,
                   MAX(CASE WHEN p.problem_number = 2 THEN p.score END) AS p2,
                   MAX(CASE WHEN p.problem_number = 3 THEN p.score END) AS p3,
                   MAX(CASE WHEN p.problem_number = 4 THEN p.score END) AS p4,
                   MAX(CASE WHEN p.problem_number = 5 THEN p.score END) AS p5,
                   MAX(CASE WHEN p.problem_number = 6 THEN p.score END) AS p6
            FROM individual_results r
            JOIN students s ON s.id = r.student_id
            LEFT JOIN problem_scores p ON p.result_id = r.id
            WHERE r.country_code = ? AND r.contest_year = ?
            GROUP BY r.id
            ORDER BY r.rank ASC, s.full_name ASC
            """,
            (code.upper(), year),
        ).fetchall()
    finally:
        conn.close()

    contest = fetch_contest_only(year)
    total_contestants = contest["num_contestants"] if contest else None

    result = []
    for row in rows:
        rel = None
        if total_contestants and row["rank"]:
            if total_contestants > 1:
                rel = (1 - ((row["rank"] - 1) / (total_contestants - 1))) * 100
            else:
                rel = 100.0
        result.append(
            {
                "full_name": row["full_name"],
                "imo_id": row["imo_id"],
                "p1": row["p1"],
                "p2": row["p2"],
                "p3": row["p3"],
                "p4": row["p4"],
                "p5": row["p5"],
                "p6": row["p6"],
                "total_score": row["total_score"],
                "rank": row["rank"],
                "rel_rank": rel,
                "award": row["award"],
            }
        )
    return result


def fetch_country_years(code: str) -> list[int]:
    if not DB_PATH.exists():
        return []
    conn = sqlite3.connect(DB_PATH)
    try:
        rows = conn.execute(
            """
            SELECT DISTINCT contest_year
            FROM individual_results
            WHERE country_code = ?
            ORDER BY contest_year DESC
            """,
            (code.upper(),),
        ).fetchall()
    finally:
        conn.close()
    return [int(r[0]) for r in rows]


def fetch_year_info(year: int) -> sqlite3.Row | None:
    if not DB_PATH.exists():
        return None
    conn = sqlite3.connect(DB_PATH)
    conn.row_factory = sqlite3.Row
    try:
        row = conn.execute(
            """
            SELECT y.year,
                   y.general_info_text,
                   y.num_countries AS y_num_countries,
                   y.num_contestants AS y_num_contestants,
                   y.num_female AS y_num_female,
                   y.awards_max_text,
                   y.awards_medals_text,
                   c.contest_number,
                   c.host_country_code,
                   c.host_country_name,
                   c.city,
                   c.date_text,
                   c.num_countries AS c_num_countries,
                   c.num_contestants AS c_num_contestants,
                   c.num_contestants_female AS c_num_female
            FROM year_info y
            LEFT JOIN contests c ON c.year = y.year
            WHERE y.year = ?
            """,
            (year,),
        ).fetchone()
    finally:
        conn.close()
    return row


def fetch_contest_only(year: int) -> sqlite3.Row | None:
    if not DB_PATH.exists():
        return None
    conn = sqlite3.connect(DB_PATH)
    conn.row_factory = sqlite3.Row
    try:
        row = conn.execute(
            """
            SELECT year,
                   contest_number,
                   host_country_code,
                   host_country_name,
                   city,
                   date_text,
                   num_countries,
                   num_contestants,
                   num_contestants_female
            FROM contests
            WHERE year = ?
            """,
            (year,),
        ).fetchone()
    finally:
        conn.close()
    return row


def ordinal(n: int | None) -> str:
    if not n:
        return ""
    if 10 <= n % 100 <= 20:
        suffix = "th"
    else:
        suffix = {1: "st", 2: "nd", 3: "rd"}.get(n % 10, "th")
    return f"{n}{suffix}"


def compute_awards(year: int) -> dict[str, dict[str, int | None]]:
    if not DB_PATH.exists():
        return {}
    conn = sqlite3.connect(DB_PATH)
    try:
        rows = conn.execute(
            """
            SELECT award,
                   COUNT(*) AS count,
                   MIN(total_score) AS cutoff
            FROM individual_results
            WHERE contest_year = ? AND award IS NOT NULL AND award != ''
            GROUP BY award
            """,
            (year,),
        ).fetchall()
    finally:
        conn.close()

    def normalize(label: str) -> str | None:
        lower = label.lower()
        if "gold" in lower:
            return "gold"
        if "silver" in lower:
            return "silver"
        if "bronze" in lower:
            return "bronze"
        if "honour" in lower or "honor" in lower:
            return "hm"
        return None

    awards: dict[str, dict[str, int | None]] = {}
    for award, count, cutoff in rows:
        key = normalize(award)
        if not key:
            continue
        awards[key] = {"count": int(count), "cutoff": int(cutoff) if cutoff is not None else None}
    return awards


def get_prev_next_year(year: int) -> tuple[int | None, int | None]:
    prev_year = year - 1
    next_year = year + 1
    has_prev = fetch_contest_only(prev_year) is not None
    has_next = fetch_contest_only(next_year) is not None
    return (prev_year if has_prev else None, next_year if has_next else None)


def year_nav_links(year: int, active: str) -> list[dict[str, str | bool]]:
    return [
        {"label": "Country results", "href": url_for("imo.country_results", year=year), "active": active == "country"},
        {"label": "Individual results", "href": url_for("imo.individual_results", year=year), "active": active == "individual"},
        {"label": "Statistics", "href": url_for("imo.statistics", year=year), "active": active == "statistics"},
    ]


def fetch_individual_scores(year: int) -> list[sqlite3.Row]:
    if not DB_PATH.exists():
        return []
    conn = sqlite3.connect(DB_PATH)
    conn.row_factory = sqlite3.Row
    try:
        rows = conn.execute(
            """
            SELECT r.id AS result_id,
                   r.country_code,
                   r.total_score,
                   r.award,
                   MAX(CASE WHEN p.problem_number = 1 THEN p.score END) AS p1,
                   MAX(CASE WHEN p.problem_number = 2 THEN p.score END) AS p2,
                   MAX(CASE WHEN p.problem_number = 3 THEN p.score END) AS p3,
                   MAX(CASE WHEN p.problem_number = 4 THEN p.score END) AS p4,
                   MAX(CASE WHEN p.problem_number = 5 THEN p.score END) AS p5,
                   MAX(CASE WHEN p.problem_number = 6 THEN p.score END) AS p6
            FROM individual_results r
            LEFT JOIN problem_scores p ON p.result_id = r.id
            WHERE r.contest_year = ?
            GROUP BY r.id
            """,
            (year,),
        ).fetchall()
    finally:
        conn.close()
    return rows


def compute_country_results(year: int) -> list[dict]:
    rows = fetch_individual_scores(year)
    if not rows:
        return []

    conn = sqlite3.connect(DB_PATH)
    conn.row_factory = sqlite3.Row
    try:
        country_names = {
            row["code"]: row["name"]
            for row in conn.execute("SELECT code, name FROM countries").fetchall()
        }
    finally:
        conn.close()

    def award_key(label: str | None) -> str | None:
        if not label:
            return None
        lower = label.lower()
        if "gold" in lower:
            return "gold"
        if "silver" in lower:
            return "silver"
        if "bronze" in lower:
            return "bronze"
        if "honour" in lower or "honor" in lower:
            return "hm"
        return None

    by_country: dict[str, dict] = {}
    for row in rows:
        code = row["country_code"]
        if not code:
            continue
        entry = by_country.setdefault(
            code,
            {
                "country_code": code,
                "country_name": country_names.get(code, code),
                "team_size": 0,
                "team_male": None,
                "team_female": None,
                "p1": 0,
                "p2": 0,
                "p3": 0,
                "p4": 0,
                "p5": 0,
                "p6": 0,
                "total": 0,
                "rank": None,
                "gold": 0,
                "silver": 0,
                "bronze": 0,
                "hm": 0,
            },
        )
        entry["team_size"] += 1
        entry["p1"] += row["p1"] or 0
        entry["p2"] += row["p2"] or 0
        entry["p3"] += row["p3"] or 0
        entry["p4"] += row["p4"] or 0
        entry["p5"] += row["p5"] or 0
        entry["p6"] += row["p6"] or 0
        entry["total"] += row["total_score"] or 0

        key = award_key(row["award"])
        if key == "gold":
            entry["gold"] += 1
        elif key == "silver":
            entry["silver"] += 1
        elif key == "bronze":
            entry["bronze"] += 1
        elif key == "hm":
            entry["hm"] += 1

    ranked = sorted(
        by_country.values(),
        key=lambda r: (-r["total"], r["country_name"]),
    )
    current_rank = 0
    last_total = None
    for idx, entry in enumerate(ranked, start=1):
        if last_total is None or entry["total"] != last_total:
            current_rank = idx
            last_total = entry["total"]
        entry["rank"] = current_rank
    return ranked


def compute_country_team_results(code: str) -> list[dict]:
    if not DB_PATH.exists():
        return []
    conn = sqlite3.connect(DB_PATH)
    try:
        years = [
            row[0]
            for row in conn.execute(
                "SELECT DISTINCT contest_year FROM individual_results WHERE country_code = ? ORDER BY contest_year DESC;",
                (code.upper(),),
            ).fetchall()
        ]
    finally:
        conn.close()

    results = []
    for year in years:
        rows = compute_country_results(year)
        for row in rows:
            if row["country_code"] == code.upper():
                entry = dict(row)
                entry["year"] = year
                results.append(entry)
                break
    return results


def compute_statistics(year: int) -> dict:
    rows = fetch_individual_scores(year)
    if not rows:
        return {}

    scores = {i: [] for i in range(1, 7)}
    totals = []
    for row in rows:
        totals.append(row["total_score"] or 0)
        for i, key in enumerate(["p1", "p2", "p3", "p4", "p5", "p6"], start=1):
            scores[i].append(row[key] or 0)

    def mean(vals: list[int]) -> float:
        return sum(vals) / len(vals) if vals else 0.0

    def stddev(vals: list[int]) -> float:
        if not vals:
            return 0.0
        m = mean(vals)
        return (sum((v - m) ** 2 for v in vals) / len(vals)) ** 0.5

    def corr(x: list[int], y: list[int]) -> float:
        if not x or not y:
            return 0.0
        mx = mean(x)
        my = mean(y)
        sx = stddev(x)
        sy = stddev(y)
        if sx == 0 or sy == 0:
            return 0.0
        cov = sum((a - mx) * (b - my) for a, b in zip(x, y)) / len(x)
        return cov / (sx * sy)

    counts = {s: [0] * 6 for s in range(0, 8)}
    means = []
    maxs = []
    sigmas = []
    corr_sum = []
    corr_matrix = {i: [] for i in range(1, 7)}

    for i in range(1, 7):
        vals = scores[i]
        for s in range(0, 8):
            counts[s][i - 1] = sum(1 for v in vals if v == s)
        means.append(mean(vals))
        maxs.append(max(vals) if vals else 0)
        sigmas.append(stddev(vals))
        corr_sum.append(corr(vals, totals))
        for j in range(1, 7):
            corr_matrix[i].append(corr(vals, scores[j]))

    return {
        "counts": counts,
        "means": means,
        "maxs": maxs,
        "sigmas": sigmas,
        "corr_sum": corr_sum,
        "corr_matrix": corr_matrix,
    }


def fetch_hall_of_fame(sort_by: str = "awards") -> list[dict]:
    if not DB_PATH.exists():
        return []
    conn = sqlite3.connect(DB_PATH)
    conn.row_factory = sqlite3.Row
    try:
        rows = conn.execute(
            """
            SELECT s.imo_id,
                   s.full_name,
                   GROUP_CONCAT(DISTINCT r.country_code) AS country_codes,
                   MAX(r.contest_year) AS last_year,
                   SUM(CASE WHEN r.award LIKE '%Gold%' THEN 1 ELSE 0 END) AS gold,
                   SUM(CASE WHEN r.award LIKE '%Silver%' THEN 1 ELSE 0 END) AS silver,
                   SUM(CASE WHEN r.award LIKE '%Bronze%' THEN 1 ELSE 0 END) AS bronze,
                   SUM(CASE WHEN r.award LIKE '%Honour%' OR r.award LIKE '%Honor%' THEN 1 ELSE 0 END) AS hm,
                   COUNT(*) AS participations
            FROM individual_results r
            JOIN students s ON s.id = r.student_id
            GROUP BY s.id
            """
        ).fetchall()
    finally:
        conn.close()
    normalized_sort = sort_by if sort_by in {"awards", "participations"} else "awards"

    def sort_key(row: sqlite3.Row) -> tuple:
        if normalized_sort == "participations":
            return (
                int(row["participations"] or 0),
                int(row["gold"] or 0),
                int(row["silver"] or 0),
                int(row["bronze"] or 0),
                int(row["hm"] or 0),
            )
        return (
            int(row["gold"] or 0),
            int(row["silver"] or 0),
            int(row["bronze"] or 0),
            int(row["hm"] or 0),
            int(row["participations"] or 0),
        )

    ordered = sorted(
        rows,
        key=lambda r: (tuple(-v for v in sort_key(r)), r["full_name"]),
    )

    ranked = []
    last_key = None
    current_rank = 0
    for idx, row in enumerate(ordered, start=1):
        key = sort_key(row)
        if last_key is None or key != last_key:
            current_rank = idx
            last_key = key
        ranked.append(
            {
                "imo_id": row["imo_id"],
                "full_name": row["full_name"],
                "country_codes": row["country_codes"],
                "last_year": row["last_year"],
                "gold": row["gold"],
                "silver": row["silver"],
                "bronze": row["bronze"],
                "hm": row["hm"],
                "participations": row["participations"],
                "rank": current_rank,
            }
        )
    return ranked


@imo_bp.route("/", strict_slashes=False)
def home():
    return render_template(
        "home.html",
        show_top_nav=True,
        nav_items=build_nav_items(TOP_NAV_ITEMS),
        imo_logo_link="https://www.imo-official.org/",
    )


@imo_bp.route("/about")
def about():
    return redirect("https://www.imo-official.org/general.aspx")


@imo_bp.route("/countries")
def countries():
    rows = fetch_countries()
    return render_template(
        "countries.html",
        show_top_nav=False,
        sidebar_items=build_nav_items(SIDEBAR_ITEMS),
        active_nav="countries",
        rows=rows,
        imo_logo_link="https://www.imo-official.org/countries.aspx",
    )


@imo_bp.route("/countries/<code>")
def country_info(code: str):
    country = fetch_country_by_code(code)
    if country is None:
        abort(404)
    host_years = fetch_country_host_years(code)
    performance = fetch_country_performance(code)
    return render_template(
        "country_info.html",
        show_top_nav=False,
        sidebar_items=build_nav_items(SIDEBAR_ITEMS),
        active_nav="countries",
        country=country,
        host_years=host_years,
        performance=performance,
        imo_logo_link=f"https://www.imo-official.org/country_info.aspx?code={code.upper()}",
    )


@imo_bp.route("/hall-of-fame")
def hall_of_fame():
    sort_by = request.args.get("sort", "awards")
    normalized_sort = sort_by if sort_by in {"awards", "participations"} else "awards"
    rows = fetch_hall_of_fame(normalized_sort)
    return render_template(
        "hall_of_fame.html",
        show_top_nav=False,
        sidebar_items=build_nav_items(SIDEBAR_ITEMS),
        active_nav="hall",
        rows=rows,
        sort_by=normalized_sort,
        imo_logo_link="https://www.imo-official.org/hall.aspx",
    )


@imo_bp.route("/timeline")
def timeline():
    rows = fetch_timeline()
    years_with_results = fetch_years_with_results()
    return render_template(
        "timeline.html",
        show_top_nav=False,
        sidebar_items=build_nav_items(SIDEBAR_ITEMS),
        active_nav="timeline",
        rows=rows,
        years_with_results=years_with_results,
        imo_logo_link="https://www.imo-official.org/organizer.aspx",
    )


@imo_bp.route("/years/<int:year>/individual-results")
def individual_results(year: int):
    sort_by = request.args.get("sort", "total")
    normalized_sort = sort_by if sort_by in {"total", "p1", "p2", "p3", "p4", "p5", "p6"} else "total"
    rows = fetch_individual_results(year, normalized_sort)
    contest = fetch_contest_only(year)
    title = f"{ordinal(contest['contest_number'])} IMO {year}" if contest else f"IMO {year}"
    prev_year, next_year = get_prev_next_year(year)
    prev_link = url_for("imo.individual_results", year=prev_year) if prev_year else None
    next_link = url_for("imo.individual_results", year=next_year) if next_year else None
    return render_template(
        "individual_results.html",
        show_top_nav=False,
        sidebar_items=build_nav_items(SIDEBAR_ITEMS),
        active_nav="results",
        year=year,
        title=title,
        prev_link=prev_link,
        next_link=next_link,
        year_links=year_nav_links(year, "individual"),
        sort_by=normalized_sort,
        rows=rows,
        imo_logo_link=f"https://www.imo-official.org/year_individual_r.aspx?year={year}",
    )


@imo_bp.route("/years/<int:year>/statistics")
def statistics(year: int):
    stats = compute_statistics(year)
    contest = fetch_contest_only(year)
    if contest is None:
        abort(404)
    title = f"{ordinal(contest['contest_number'])} IMO {year}"
    prev_year, next_year = get_prev_next_year(year)
    prev_link = url_for("imo.statistics", year=prev_year) if prev_year else None
    next_link = url_for("imo.statistics", year=next_year) if next_year else None
    return render_template(
        "statistics.html",
        show_top_nav=False,
        sidebar_items=build_nav_items(SIDEBAR_ITEMS),
        active_nav="results",
        year=year,
        title=title,
        prev_link=prev_link,
        next_link=next_link,
        year_links=year_nav_links(year, "statistics"),
        stats=stats,
        imo_logo_link=f"https://www.imo-official.org/year_statistics.aspx?year={year}",
    )


@imo_bp.route("/years/<int:year>/country-results")
def country_results(year: int):
    rows = compute_country_results(year)
    contest = fetch_contest_only(year)
    if contest is None:
        abort(404)
    sort_by = request.args.get("sort", "total")
    normalized_sort = sort_by if sort_by in {"total", "awards", "p1", "p2", "p3", "p4", "p5", "p6"} else "total"

    def num(value) -> int:
        return int(value) if value is not None else 0

    if normalized_sort == "total":
        rows = sorted(rows, key=lambda r: (-num(r["total"]), r["country_name"]))
    elif normalized_sort in {"p1", "p2", "p3", "p4", "p5", "p6"}:
        rows = sorted(
            rows,
            key=lambda r: (
                -num(r[normalized_sort]),
                -num(r["total"]),
                num(r["rank"]),
                r["country_name"],
            ),
        )
    elif normalized_sort == "awards":
        rows = sorted(
            rows,
            key=lambda r: (
                -num(r["gold"]),
                -num(r["silver"]),
                -num(r["bronze"]),
                -num(r["hm"]),
                -num(r["total"]),
                num(r["rank"]),
                r["country_name"],
            ),
        )

    title = f"{ordinal(contest['contest_number'])} IMO {year}"
    prev_year, next_year = get_prev_next_year(year)
    prev_link = url_for("imo.country_results", year=prev_year) if prev_year else None
    next_link = url_for("imo.country_results", year=next_year) if next_year else None
    return render_template(
        "country_results.html",
        show_top_nav=False,
        sidebar_items=build_nav_items(SIDEBAR_ITEMS),
        active_nav="results",
        year=year,
        title=title,
        prev_link=prev_link,
        next_link=next_link,
        year_links=year_nav_links(year, "country"),
        rows=rows,
        sort_by=normalized_sort,
        imo_logo_link=f"https://www.imo-official.org/year_country_r.aspx?year={year}",
    )


@imo_bp.route("/countries/<code>/team-results")
def country_team_results(code: str):
    country = fetch_country_by_code(code)
    if country is None:
        abort(404)
    sort_by = request.args.get("sort", "year")
    normalized_sort = sort_by if sort_by in {"year", "p1", "p2", "p3", "p4", "p5", "p6", "total", "rank", "awards"} else "year"
    rows = compute_country_team_results(code)

    def num(value) -> int:
        return int(value) if value is not None else 0

    def awards_key(row: dict) -> tuple:
        return (num(row["gold"]), num(row["silver"]), num(row["bronze"]), num(row["hm"]))

    if normalized_sort == "rank":
        rows = sorted(rows, key=lambda r: (num(r["rank"]), -num(r["total"]), -num(r["year"])))
    elif normalized_sort == "total":
        rows = sorted(rows, key=lambda r: (-num(r["total"]), num(r["rank"]), -num(r["year"])))
    elif normalized_sort in {"p1", "p2", "p3", "p4", "p5", "p6"}:
        rows = sorted(rows, key=lambda r: (-num(r[normalized_sort]), -num(r["total"]), num(r["rank"]), -num(r["year"])))
    elif normalized_sort == "awards":
        rows = sorted(rows, key=lambda r: (tuple(-v for v in awards_key(r)), -num(r["total"]), -num(r["year"])))
    else:
        rows = sorted(rows, key=lambda r: -num(r["year"]))
    return render_template(
        "country_team_results.html",
        show_top_nav=False,
        sidebar_items=build_nav_items(SIDEBAR_ITEMS),
        active_nav="countries",
        country=country,
        rows=rows,
        sort_by=normalized_sort,
        country_links=[
            {"label": "Team results", "href": url_for("imo.country_team_results", code=code), "active": True},
            {"label": "Individual results", "href": url_for("imo.country_individual_results", code=code), "active": False},
            {"label": "Hall of fame", "href": url_for("imo.country_hall_of_fame", code=code), "active": False},
        ],
        imo_logo_link=f"https://www.imo-official.org/country_team_r.aspx?code={code.upper()}",
    )


@imo_bp.route("/countries/<code>/individual-results")
def country_individual_results(code: str):
    country = fetch_country_by_code(code)
    if country is None:
        abort(404)
    sort_by = request.args.get("sort", "year")
    normalized_sort = sort_by if sort_by in {"year", "rank", "total", "p1", "p2", "p3", "p4", "p5", "p6"} else "year"
    rows = fetch_country_individual_results(code, normalized_sort)
    return render_template(
        "country_individual_results.html",
        show_top_nav=False,
        sidebar_items=build_nav_items(SIDEBAR_ITEMS),
        active_nav="countries",
        country=country,
        rows=rows,
        sort_by=normalized_sort,
        country_links=[
            {"label": "Team results", "href": url_for("imo.country_team_results", code=code), "active": False},
            {"label": "Individual results", "href": url_for("imo.country_individual_results", code=code), "active": True},
            {"label": "Hall of fame", "href": url_for("imo.country_hall_of_fame", code=code), "active": False},
        ],
        imo_logo_link=f"https://www.imo-official.org/country_individual_r.aspx?code={code.upper()}",
    )


@imo_bp.route("/countries/<code>/hall-of-fame")
def country_hall_of_fame(code: str):
    country = fetch_country_by_code(code)
    if country is None:
        abort(404)
    sort_by = request.args.get("sort", "awards")
    normalized_sort = sort_by if sort_by in {"awards", "participations"} else "awards"
    rows = fetch_country_hall_of_fame(code, normalized_sort)
    return render_template(
        "country_hall_of_fame.html",
        show_top_nav=False,
        sidebar_items=build_nav_items(SIDEBAR_ITEMS),
        active_nav="countries",
        country=country,
        rows=rows,
        sort_by=normalized_sort,
        country_links=[
            {"label": "Team results", "href": url_for("imo.country_team_results", code=code), "active": False},
            {"label": "Individual results", "href": url_for("imo.country_individual_results", code=code), "active": False},
            {"label": "Hall of fame", "href": url_for("imo.country_hall_of_fame", code=code), "active": True},
        ],
        imo_logo_link=f"https://www.imo-official.org/country_hall.aspx?code={code.upper()}",
    )


@imo_bp.route("/countries/<code>/team-results/<int:year>")
def country_team_year(code: str, year: int):
    country = fetch_country_by_code(code)
    if country is None:
        abort(404)
    rows = fetch_country_team_year(code, year)
    years = fetch_country_years(code)
    prev_year = None
    next_year = None
    if year in years:
        idx = years.index(year)
        if idx + 1 < len(years):
            prev_year = years[idx + 1]
        if idx - 1 >= 0:
            next_year = years[idx - 1]

    summary = None
    for entry in compute_country_results(year):
        if entry["country_code"] == code.upper():
            award_list = (
                ["G"] * entry["gold"]
                + ["S"] * entry["silver"]
                + ["B"] * entry["bronze"]
                + ["HM"] * entry["hm"]
            )
            summary = {
                "total": entry["total"],
                "rank": entry["rank"],
                "gold": entry["gold"],
                "silver": entry["silver"],
                "bronze": entry["bronze"],
                "hm": entry["hm"],
                "p1": entry["p1"],
                "p2": entry["p2"],
                "p3": entry["p3"],
                "p4": entry["p4"],
                "p5": entry["p5"],
                "p6": entry["p6"],
                "award_list": ", ".join(award_list),
            }
            break
    return render_template(
        "country_team_year.html",
        show_top_nav=False,
        sidebar_items=build_nav_items(SIDEBAR_ITEMS),
        active_nav="countries",
        country=country,
        year=year,
        prev_year=prev_year,
        next_year=next_year,
        rows=rows,
        summary=summary,
        imo_logo_link=f"https://www.imo-official.org/team_r.aspx?code={code.upper()}&year={year}",
    )


@imo_bp.route("/participants/<int:imo_id>")
def participant(imo_id: int):
    person = fetch_participant(imo_id)
    if person is None:
        abort(404)
    rows = fetch_participant_results(imo_id)
    return render_template(
        "participant.html",
        show_top_nav=False,
        sidebar_items=build_nav_items(SIDEBAR_ITEMS),
        active_nav="results",
        person=person,
        rows=rows,
        imo_logo_link=f"https://www.imo-official.org/participant_r.aspx?id={imo_id}",
    )


@imo_bp.route("/years/<int:year>")
def year_info(year: int):
    contest = fetch_contest_only(year)
    if contest is None:
        abort(404)

    contest_number = contest["contest_number"]
    title = f"{ordinal(contest_number)} IMO {year}" if contest_number else f"IMO {year}"
    prev_year, next_year = get_prev_next_year(year)
    prev_link = url_for("imo.year_info", year=prev_year) if prev_year else None
    next_link = url_for("imo.year_info", year=next_year) if next_year else None

    host_country_code = contest["host_country_code"]
    host_country_name = contest["host_country_name"]
    city = contest["city"]
    date_text = contest["date_text"]

    num_countries = contest["num_countries"]
    num_contestants = contest["num_contestants"]
    num_female = contest["num_contestants_female"]

    awards = compute_awards(year)

    return render_template(
        "year_info.html",
        show_top_nav=False,
        sidebar_items=build_nav_items(SIDEBAR_ITEMS),
        active_nav="timeline",
        year=year,
        title=title,
        prev_link=prev_link,
        next_link=next_link,
        host_country_code=host_country_code,
        host_country_name=host_country_name,
        city=city,
        date_text=date_text,
        num_countries=num_countries,
        num_contestants=num_contestants,
        num_female=num_female,
        awards=awards,
        year_links=year_nav_links(year, "info"),
        imo_logo_link=f"https://www.imo-official.org/year_info.aspx?year={year}",
    )


@imo_bp.route("/results")
def results():
    years, flat_rows = fetch_results_matrix()
    fallback_ranks: dict[int, dict[str, int]] = {}
    for year in years:
        computed = compute_country_results(year)
        if computed:
            fallback_ranks[year] = {entry["country_code"]: entry["rank"] for entry in computed}
    # pivot into per-country dicts for template
    by_country: dict[str, dict] = {}
    for row in flat_rows:
        code = row["country_code"]
        if code not in by_country:
            by_country[code] = {
                "country_code": code,
                "country_name": row["country_name"] or code,
                "scores": {},
            }
        value = row["score"]
        if value is None:
            value = fallback_ranks.get(row["year"], {}).get(code)
        by_country[code]["scores"][row["year"]] = value
    countries = [by_country[k] for k in sorted(by_country.keys(), key=lambda k: by_country[k]["country_name"])]
    return render_template(
        "results.html",
        show_top_nav=False,
        sidebar_items=build_nav_items(SIDEBAR_ITEMS),
        active_nav="results",
        years=years,
        countries=countries,
        imo_logo_link="https://www.imo-official.org/results.aspx",
    )


@imo_bp.route("/search")
def search():
    return redirect("https://www.imo-official.org/search.aspx")


@imo_bp.route("/problems")
def problems():
    return redirect("https://www.imo-official.org/problems.aspx")


@imo_bp.route("/resources")
def resources():
    return redirect("https://www.imo-official.org/links.aspx")


def create_app() -> Flask:
    app = Flask(__name__)
    app.register_blueprint(imo_bp)
    return app


if __name__ == "__main__":
    create_app().run(debug=True)
