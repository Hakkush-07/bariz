"""The compact search language and its equivalent visual form."""

from dataclasses import dataclass, field
from itertools import zip_longest
import re


class QueryError(ValueError):
    pass


def quote(value):
    # Backslashes belong to LaTeX, so a doubled quote represents one literal quote.
    if re.fullmatch(r"[\w.><=]+[\w.><=-]*", value) and value not in {"AND", "OR"}:
        return value
    return '"' + value.replace('"', '""') + '"'


@dataclass
class Query:
    required: list[str] = field(default_factory=list)
    either: list[list[str]] = field(default_factory=list)
    excluded: list[str] = field(default_factory=list)
    tags: list[str] = field(default_factory=list)
    excluded_tags: list[str] = field(default_factory=list)
    sources: list[str] = field(default_factory=list)
    excluded_sources: list[str] = field(default_factory=list)
    contest: str = ""
    country: str = ""
    subject: str = ""
    year: str = ""
    problem: str = ""
    replies: str = ""
    regex: str = ""
    scope: str = "all"
    match: str = "discussion"
    mode: str = "literal"
    practice: bool = False

    def validate(self):
        if self.year:
            years = self.year.split("-")
            if not re.fullmatch(r"[0-9]{4}(-[0-9]{4})?", self.year) or years[0] > years[-1]:
                raise QueryError("Enter a year or an ascending range, such as 2010-2024.")
        if self.replies and not re.fullmatch(r"(?:[<>]=?|=)?[0-9]{1,8}", self.replies):
            raise QueryError("Use a reply count or a comparison such as replies:>=5.")
        if self.scope not in ("all", "statements", "replies"):
            raise QueryError("Choose in:all, in:statements or in:replies.")
        if self.match not in ("discussion", "post"):
            raise QueryError("Choose match:discussion or match:post.")
        if self.mode not in ("literal", "normalized", "structural"):
            raise QueryError("Choose mode:literal, mode:normalized or mode:structural.")
        if sum(len(group) for group in self.groups) + sum(map(len, (
            self.tags, self.excluded_tags, self.sources, self.excluded_sources, self.excluded
        ))) > 48:
            raise QueryError("Use at most 48 search terms and filters.")
        return self

    @property
    def groups(self):
        return [[t] for t in self.required] + self.either

    def text(self):
        parts = ['"' + t.replace('"', '""') + '"' for t in self.required]
        parts.extend("(" + " OR ".join(map(quote, group)) + ")" for group in self.either)
        parts.extend("-" + quote(t) for t in self.excluded)
        for prefix, terms in (
            ("tag", self.tags), ("-tag", self.excluded_tags),
            ("source", self.sources), ("-source", self.excluded_sources),
        ):
            parts.extend(prefix + ":" + quote(term) for term in terms)
        for name in ("contest", "country", "subject", "year", "problem", "replies", "regex"):
            if value := getattr(self, name):
                parts.append(name + ":" + quote(value))
        if self.scope != "all":
            parts.append("in:" + self.scope)
        if self.match != "discussion":
            parts.append("match:" + self.match)
        if self.mode != "literal":
            parts.append("mode:" + self.mode)
        if self.practice:
            parts.append("practice:on")
        return " ".join(parts)


TOKEN = re.compile(
    r'(?P<bracket>[()])|(?P<minus>-?)(?:(?P<field>[A-Za-z]+):)?'
    r'(?:"(?P<quoted>(?:[^"]|"")*)"|(?P<plain>[^"\s()]+))'
)


def _tokens(text):
    pos = 0
    while pos < len(text):
        if text[pos].isspace():
            pos += 1
            continue
        token = TOKEN.match(text, pos)
        if not token:
            raise QueryError('Close the quotation marks. Use "" inside a phrase for a literal quote.')
        pos = token.end()
        if token["bracket"]:
            yield token["bracket"], ""
            continue
        quoted = token["quoted"] is not None
        value = token["quoted"].replace('""', '"') if quoted else token["plain"]
        value = value.strip()
        name = (token["minus"] or "") + (token["field"] or "").lower()
        if not quoted and not name and value in {"OR", "AND"}:
            yield value, ""
        else:
            if not value or (not name and not quoted and (value == "-" or re.fullmatch(r"[A-Za-z]+:", value))):
                raise QueryError("Provide a value after each filter or exclusion.")
            yield name or ("phrase" if quoted else "word"), value


def parse(text):
    """Spaces in plain text preserve phrase search. AND separates required terms."""
    if len(text) > 4096 or "\x00" in text:
        raise QueryError("Use a query of at most 4,096 characters without null bytes.")
    q = Query()
    lists = {"-": q.excluded, "tag": q.tags, "-tag": q.excluded_tags,
             "source": q.sources, "-source": q.excluded_sources}
    seen = set()
    tokens = list(_tokens(text))
    i = 0
    while i < len(tokens):
        key, value = tokens[i]
        i += 1
        if key == "(":
            group = []
            while i < len(tokens) and tokens[i][0] in ("word", "phrase"):
                group.append(tokens[i][1])
                i += 1
                if i == len(tokens) or tokens[i][0] != "OR":
                    break
                i += 1
                if i == len(tokens) or tokens[i][0] not in ("word", "phrase"):
                    raise QueryError("Add another term after OR.")
            if len(group) < 2 or i == len(tokens) or tokens[i][0] != ")":
                raise QueryError('Use (inversion OR homothety). Quote phrases and formulas with parentheses.')
            i += 1
            q.either.append(group)
        elif key in ("word", "phrase"):
            while key == "word" and i < len(tokens) and tokens[i][0] == "word":
                value += " " + tokens[i][1]
                i += 1
            q.required.append(value)
        elif key in lists:
            lists[key].append(value)
        elif key == "AND":
            if i == 1 or i == len(tokens) or tokens[i][0] == "AND":
                raise QueryError("Add a term on both sides of AND.")
        elif key in (")", "OR"):
            raise QueryError("Put alternatives in parentheses, as in (inversion OR homothety).")
        elif key in ("contest", "year", "country", "problem", "subject", "replies",
                     "regex", "in", "match", "mode", "practice"):
            if key in seen:
                raise QueryError(f"Specify {key} only once.")
            seen.add(key)
            if key == "practice":
                if value.lower() not in ("on", "off"):
                    raise QueryError("Use practice:on or practice:off.")
                q.practice = value.lower() == "on"
            elif key in ("in", "match", "mode"):
                setattr(q, "scope" if key == "in" else key, value.lower())
            else:
                setattr(q, key, value)
        else:
            raise QueryError(f'Unknown filter “{key}”. Quote the entire term to search for literal text.')
    return q.validate()


def form_values(form):
    """Keep the original POST form and integrations working."""
    def values(name):
        return [s.strip() for s in form.getlist(name) if s.strip()]

    q = Query(
        required=values("post_text_include"), excluded=values("post_text_exclude"),
        tags=values("tag_include"), excluded_tags=values("tag_exclude"),
        sources=values("source_include"), excluded_sources=values("source_exclude"),
        regex=form.get("post_text_7", ""), scope="statements" if "question" in form else "all",
    )
    for pair in zip_longest(form.getlist("post_text_or_left"), form.getlist("post_text_or_right"), fillvalue=""):
        terms = [s.strip() for s in pair if s.strip()]
        if len(terms) > 1:
            q.either.append(terms)
        else:
            q.required.extend(terms)
    return q.validate()
