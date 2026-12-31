"""Derive problem names from the printed labels and headings during an offline build."""

import re
from collections import Counter, defaultdict
from itertools import groupby


_SUBJECTS = {"algebra": "a", "combinatorics": "c", "geometry": "g", "number theory": "n"}
_ORDINALS = "first second third fourth fifth sixth seventh eighth ninth tenth eleventh twelfth".split()
_ROMAN = "i ii iii iv v vi vii viii ix x xi xii".split()
_DAY = re.compile(r"^(?:day[ -](\d+|[ivx]+)\b|(first|second|third|fourth) day\b)")
_DIVISION = re.compile(
    r"^(?:grades?|high schools|levels?|junior|senior|tst|test|round|written exam|additional exam|oral exam|"
    r"mid-terms|finals|stage |quiz |mock bmo|mariehamn|austrian-poland|category |"
    r"(?:first|second|third|fourth) (?:test|round|exam)|\w+ group|teachers|relmo|relsmo)"
)
# Both the repeated label and the intended number are identified in the archived sources.
_CORRECTIONS = {
    ("egmo/2017", "c6h1425420p8029369"): "4",
    ("bxmo/2019", "c6h1829779p12248261"): "2",
}


def _ordinal(value):
    for words in (_ORDINALS, _ROMAN):
        if value in words:
            return str(words.index(value) + 1)
    return value


def _qualifier(section):
    """Keep the division or test, dropping incidental dates and day headings."""
    section = section.replace("team selection test ", "tst ").replace(" #", " ")
    if match := re.fullmatch(r"test (\d+) · (junior|senior)", section):
        return f"test{match[1]}.{match[2][0]}"
    if match := re.match(r"night\s*(\d+(?:,\d+)?)\b", section):
        return "night" + match[1].replace(",", "-") + "."
    if match := re.fullmatch(r"(\w+) round, grade (\d+)", section):
        return f"round{_ordinal(match[1])}.p{match[2]}."
    if match := re.match(r"(?:grades?(?: level)? |high schools-)([\divx]+)(?:[-,]([\divx]+))?\b", section):
        grade = _ordinal(match[1])
        if match[2]:
            grade += "-" + _ordinal(match[2])
        return "p" + grade + ("-advanced" if "advanced" in section else "") + "."
    if match := re.fullmatch(r"(?:(\d+)(?:st|nd|rd|th)|(\w+)) grade", section):
        return "p" + _ordinal(match[1] or match[2]) + "."
    season = re.search(r"\b(fall|spring)\b", section)
    level = re.search(r"(junior|senior)[ -]+([aop])[ -]level", section)
    if level:
        return (season[1] + "." if season else "") + level[1][0] + level[2]
    if match := re.match(r"(?:juniors?|seniors?|individual|team)\b", section):
        return match[0][0]
    if match := re.match(r"(quiz|test|tstst|tst|stage|set|round|level|region|part)\s*(\d+(?:\.\d+)?|[a-z])\b(\+?)", section):
        prefix = "q" if match[1] == "quiz" else match[1]
        return prefix + match[2] + ("-plus" if match[3] else "") + "."
    if match := re.match(r"(\w+) (round|exam|test)\b", section):
        if match[1] in _ORDINALS:
            return match[2] + _ordinal(match[1]) + "."
    for prefix, result in (("written exam", "written."), ("oral exam", "oral."),
                           ("additional exam", "extra."), ("preliminary round", "prelim."),
                           ("final round", "final.")):
        if section.startswith(prefix):
            return result
    if section in _SUBJECTS:
        return _SUBJECTS[section]
    # Short, explicit names such as 'advanced', 'Delhi region' and 'AIMO 2'.
    simple = section.removeprefix("category ").replace("+", "-plus")
    if re.fullmatch(r"[a-z0-9-]+(?: [a-z0-9-]+){0,3}", simple) and len(simple) <= 25:
        return simple.replace(" ", "-") + "."
    return ""


def _number(path, number, section, qualifier):
    if not number or "?" in number:
        return None
    if path == "indonesia/shortlist/geometry" and section.isdigit():
        return section + "." + number
    if path == "igmo-shortlist/geometry":
        year = section.replace(" christmas", "-christmas")
        return year + "." + number.partition(" (")[0].replace(" ", "")
    if path == "cono-sur-shortlist/geometry":
        return number
    if path == "rmm-shortlist/2019":
        number = {"g4 ver.i": "g4.1", "g4 ver.ii": "g4.2"}.get(number, number.replace("original p", "original.p"))
    if path.startswith("jbmo-shortlist/") and number.startswith("nt"):
        number = "n" + number[2:]
    if re.fullmatch(r"\d+(?:-\d+)?(?:\.\d+)+[a-z]?", number):
        # A label such as 8.5 already includes the grade.
        return (qualifier if qualifier.endswith(("-tests.", "-camp.")) or qualifier.startswith("level") else "p") + number
    if re.fullmatch(r"\d+[a-z]*|[acgn]|proof", number):
        return (qualifier or ("p" if number[0].isdigit() else "")) + number
    if re.fullmatch(r"[a-z]+\d+(?:\.\d+)?|original\.p[456]|[ivx]+\.\d+|bonus", number):
        if path.startswith("malaysia/mo/") and qualifier in ("j", "s", "intermediate."):
            return qualifier.rstrip(".") + "." + number
        return number
    return None


def _sequence(rows):
    """Count through unambiguous restarts. A missing question must keep its place."""
    days = [list(items) for _, items in groupby(rows, key=lambda row: row[1])]
    if len(days) < 2 or len({r[2] for r in rows}) == len(rows):
        return rows
    for i, day in enumerate(days, 1):
        if day[0][1] != str(i) or not all(re.fullmatch(r"[1-9]\d{0,2}", r[2]) for r in day):
            return rows
        numbers = {int(r[2]) for r in day}
        if len(numbers) != len(day) or (1 not in numbers and min(numbers) != 2):
            return rows
    # Offset the printed number, not its row index. P1, P2, P4 still occupy four slots.
    result = []
    offset = 0
    for day in days:
        result.extend((pos, part, str(offset + int(label))) for pos, part, label in day)
        offset += max(int(r[2]) for r in day)
    return result


def problem_names(path, entries):
    """Key by entry position, never by problem ID. One post can serve two grades."""
    questions = [e for e in entries if e["problem_id"]]
    repeated = len(set(e["number"] for e in questions)) < len(questions)
    groups = defaultdict(list)
    sections = {}
    division = ""
    for e in entries:
        section = " ".join((e["section"] or "").lower().split()).lstrip("- ")
        section = section.replace("–", "-").replace(" - ", "-").replace("$", "").replace("^", "")
        if not e["problem_id"]:
            # Some headings sit above several days and are absent from the question rows.
            if _DIVISION.match(section):
                division = section
            continue
        sections[e["position"]] = section
        context, _, part = re.sub(r"[-,] ?day ", " · day ", section).partition(" · day ")
        part = _ordinal(part.split(" ")[0])
        day = _DAY.match(section)
        if day:
            context = division
            part = _ordinal(day[1] or day[2])
        label = _CORRECTIONS.get((path, e["problem_id"]), e["number"] or "")
        number = label.lower().strip().rstrip(".:#")
        qualifier = ""
        if path == "imo/1980":
            qualifier = context.partition(" ")[0] + "."
        elif path.startswith("russia/tst/") and day and "(group" in section:
            group = "ng" if "(group ng)" in section else "ab" if "(groups a & b)" in section else ""
            if group:
                qualifier = f"d{part}.{group}."
        elif path.startswith("mathlinks/") or path in ("igmo/2020", "igmo/2022", "igmo/2023"):
            if match := re.match(r"round (\d+)", context):
                qualifier = f"p{match[1]}."
        elif repeated or path.startswith("ukraine/kyiv-r") or ("-shortlist/" in path and context in _SUBJECTS):
            qualifier = _qualifier(context)
            if division.endswith(" group") and context in _SUBJECTS:
                qualifier = division.split()[0] + "." + qualifier
            if division in ("mid-terms", "finals") and context in _SUBJECTS:
                qualifier = division + "." + qualifier
        groups[qualifier].append((e["position"], part, number))

    candidates = {}
    for qualifier, rows in groups.items():
        for pos, _, label in _sequence(rows):
            name = _number(path, label, sections[pos], qualifier)
            if name and re.fullmatch(r"[a-z0-9-]+(?:\.[a-z0-9-]+)*", name):
                candidates[pos] = name
    # Never break a tie by import order. Ambiguous entries keep their original links.
    counts = Counter(candidates.values())
    return {pos: name for pos, name in candidates.items() if counts[name] == 1}
