"""Match posts, group by problem and collect evidence for just the visible page."""

from collections import defaultdict
import re

from .filters import event_filter
from .maths import formula_pattern, legacy_pattern
from .query import QueryError, form_values  # re-export the legacy form adapter


def _trigrams(term):
    tokens = dict.fromkeys(term[i:i + 3] for i in range(min(len(term) - 2, 32)))
    return " AND ".join('"' + token.replace('"', '""') + '"' for token in tokens)


class Term:
    def __init__(self, text, mode):
        self.text = self.anchor = text.lower()
        self.patterns = []
        if mode == "regex":
            self.patterns, self.anchor = [legacy_pattern(text)], ""
        elif mode != "literal":
            self.patterns, self.anchor = formula_pattern(self.text, mode == "structural")

    def find(self, body):
        if self.patterns:
            for pattern in self.patterns:
                if match := pattern.search(body):
                    return match.span()
        else:
            start = body.find(self.text)
            if start >= 0:
                return start, start + len(self.text)
        return None


class Matcher:
    def __init__(self, q):
        self.query = q
        self.groups = [[Term(t, q.mode) for t in group] for group in q.groups]
        if q.regex:
            self.groups.append([Term(q.regex, "regex")])
        self.excluded = [Term(t, q.mode) for t in q.excluded]
        self.full = (1 << len(self.groups)) - 1

    def spans(self, body):
        body = body.lower()
        for bit, terms in enumerate(self.groups):
            for term in terms:
                span = term.find(body)
                if span is not None:
                    yield 1 << bit, span
                    break

    def posts(self, db, terms, allowed):
        """Prefilter on the union of trigrams. Always verify the actual text."""
        clauses, params = [], []
        if self.query.scope == "statements":
            clauses.append("position = 0")
        elif self.query.scope == "replies":
            clauses.append("position > 0")
        if terms and all(len(t.anchor) >= 3 and "\x00" not in t.anchor for t in terms):
            clauses.append("id IN (SELECT rowid FROM posts_fts WHERE posts_fts MATCH ?)")
            params.append(" OR ".join("(" + _trigrams(t.anchor) + ")" for t in terms))
        if allowed is not None and len(allowed) <= 1500:
            if not allowed:
                return
            clauses.append("problem_id IN (" + ",".join("?" for _ in allowed) + ")")
            params.extend(allowed)
        sql = "SELECT problem_id, position, body FROM posts"
        if clauses:
            sql += " WHERE " + " AND ".join(clauses)
        for key, pos, body in db.execute(sql, params):
            if allowed is None or key in allowed:
                yield key, pos, body

    def matches(self, db, allowed):
        # Accumulate one bit per required group. This lets distinct replies
        # satisfy separate terms without treating their concatenation as a post.
        hits = {}
        if self.groups:
            terms = [t for group in self.groups for t in group]
            for key, pos, body in self.posts(db, terms, allowed):
                mask = sum(bit for bit, _ in self.spans(body))
                if not mask or (self.query.match == "post" and mask != self.full):
                    continue
                hit = hits.setdefault(key, [0, 0, 0, 0])
                hit[0] |= mask
                hit[1] |= int(pos == 0 and mask == self.full)
                hit[2] |= int(mask == self.full)
                hit[3] += 1
            hits = {k: v for k, v in hits.items() if v[0] == self.full}
            allowed = hits
        if self.excluded:
            for key, _, body in self.posts(db, self.excluded, allowed):
                lower = body.lower()
                if any(t.find(lower) is not None for t in self.excluded):
                    allowed.pop(key, None)
        return hits

    def annotate(self, db, results):
        for result in results:
            result.update(matches=[], statement_match=False)
        if not results or not self.groups or self.query.practice:
            return
        by_key = {r["id"]: r for r in results}
        params = ",".join("?" for _ in by_key)
        rows = db.execute(f"""
            SELECT p.problem_id, p.position, p.post_number, p.body, a.name
            FROM posts p LEFT JOIN authors a ON a.id = p.author_id
            WHERE p.problem_id IN ({params}) ORDER BY p.problem_id, p.position
        """, list(by_key))
        for key, pos, number, body, author in rows:
            if (self.query.scope == "statements" and pos) or (self.query.scope == "replies" and not pos):
                continue
            if pos == 0:
                body = by_key[key]["text"]
            spans = [span for _, span in self.spans(body)]
            if not spans or (self.query.match == "post" and len(spans) != len(self.groups)):
                continue
            if pos == 0:
                by_key[key]["statement_match"] = True
                by_key[key]["statement_parts"] = _highlight_statement(body, spans)
            elif not self.query.practice:
                by_key[key]["matches"].append({
                    "anchor": post_anchor(number, pos), "number": number, "author": author,
                    "excerpt": _excerpt(body, spans),
                })


def post_anchor(number, position):
    return f"post-{number}" if number else f"solution-{position}"


def _parts(body, spans, left, right):
    parts = []
    for start, end in sorted(spans):
        if start < left or start >= right or start == end:
            continue
        parts.append((body[left:start], False))
        parts.append((body[start:min(right, end)], True))
        left = end
    parts.append((body[left:right], False))
    return parts


def _excerpt(body, spans):
    start, end = min(spans)
    left = max(0, start - 85)
    right = min(len(body), max(start + 145, min(end + 70, start + 270)))
    return [("…" if left else "", False), *_parts(body, spans, left, right),
            ("…" if right < len(body) else "", False)]


def _highlight_statement(body, spans):
    # A mark splitting a TeX expression would prevent MathJax from typesetting it.
    formulas = re.finditer(r"\$\$.*?\$\$|\$.*?\$|\\\[.*?\\\]|\\\(.*?\\\)", body, re.S)
    for formula in formulas:
        spans = [(min(a, formula.start()), max(b, formula.end()))
                 if a < formula.end() and b > formula.start() else (a, b) for a, b in spans]
    return _parts(body, spans, 0, len(body))


def _metadata(db, q, order, subset=None):
    events, args = event_filter(q)
    columns = "p.id, p.replies"
    join = ""
    if events or order in ("newest", "oldest"):
        year = "min" if order == "oldest" else "max"
        columns += ", dates.year"
        join = ("JOIN" if events else "LEFT JOIN") + f""" (
            SELECT e.problem_id, {year}(v.year) year
            FROM contest_entries e JOIN events v ON v.contest_id = e.contest_id
            WHERE e.problem_id IS NOT NULL AND ({events or '1'})
            GROUP BY e.problem_id
        ) dates ON dates.problem_id = p.id"""
    clauses = []
    if q.scope == "replies":
        clauses.append("p.replies > 0")
    if subset is not None and len(subset) <= 1500:
        clauses.append("p.id IN (" + ",".join("?" for _ in subset) + ")")
        args.extend(subset)
    for terms, negative in ((q.tags + ([q.subject] if q.subject else []), False), (q.excluded_tags, True)):
        for term in terms:
            clauses.append("p.id " + ("NOT " if negative else "") +
                           "IN (SELECT problem_id FROM problem_tags WHERE name_lower = ?)")
            args.append(term.lower())
    for terms, negative in ((q.sources, False), (q.excluded_sources, True)):
        for term in terms:
            clauses.append("instr(p.source_lower, ?) " + ("= 0" if negative else "> 0"))
            args.append(term.lower())
    if q.replies:
        op, count = re.fullmatch(r"([<>]=?|=)?([0-9]+)", q.replies).groups()
        clauses.append(f"p.replies {op or '='} ?")
        args.append(int(count))
    where = " WHERE " + " AND ".join(clauses) if clauses else ""
    sort = {"newest": "dates.year DESC,", "oldest": "dates.year ASC NULLS LAST,",
            "replies": "p.replies DESC,"}.get(order, "")
    rows = db.execute(f"SELECT {columns} FROM problems p {join}{where} ORDER BY {sort} p.ordinal", args)
    return {r[0]: r[1] for r in rows if subset is None or r[0] in subset}


def search(db, matcher, order="relevance"):
    q = matcher.query.validate()
    # For unindexed terms, narrow down the candidates by their metadata first.
    narrow_first = not matcher.groups or any(
        len(t.anchor) < 3 for group in matcher.groups for t in group
    )
    eligible = _metadata(db, q, order) if narrow_first else None
    hits = matcher.matches(db, eligible)
    if matcher.groups and not hits:
        return []
    if eligible is None:
        eligible = _metadata(db, q, order, hits)
    keys = [key for key in eligible if not matcher.groups or key in hits]
    if order == "relevance" and hits:
        # Prefer a statement match, then a complete post, then more matching posts.
        keys.sort(key=lambda key: hits[key][1:], reverse=True)
    return keys


def matching_ids(db, values):
    try:
        return search(db, Matcher(values), "catalogue")
    except QueryError:
        return []
