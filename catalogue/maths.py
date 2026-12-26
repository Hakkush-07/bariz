"""Small, deliberately syntactic matchers for olympiad LaTeX."""

import re

from .query import QueryError


def legacy_pattern(text):
    # Bariz's original syntax opts punctuation into regular expressions with a dot.
    special = r"\{}()[]^+$*?|"
    for char in special:
        text = text.replace(char, "\\" + char)
    for char in special:
        text = text.replace("\\" + char + ".", char)
    try:
        return re.compile(text.replace(r"\.", "."))
    except (re.error, OverflowError, RecursionError) as exc:
        raise QueryError("Check the math regex, especially brackets and operators.") from exc


TOKEN = re.compile(r"\\[a-z]+|\\.|[^\s]")
SPACE = r"(?:\s|\\[,!;:]|\\(?:left|right|quad|qquad)\b)*+"
FRACTIONS = {r"\frac", r"\dfrac", r"\tfrac"}


def formula_pattern(text, structural):
    """Allow spacing and fraction styles. Structural mode renames single letters
    consistently and recognizes reversed two-letter sums in braces.
    """
    tokens = [t for t in TOKEN.findall(text) if not re.fullmatch(SPACE, t)]
    if not tokens or len(tokens) > 180:
        raise QueryError("Use a formula with between 1 and 180 tokens.")

    def expression(parts):
        names = {}
        pattern = []
        for token in parts:
            if token in FRACTIONS:
                token_pattern = r"\\[dt]?frac"
            elif structural and re.fullmatch("[a-z]", token):
                if token in names:
                    token_pattern = fr"\{names[token]}"
                else:
                    # Distinct variables may not collapse onto one letter.
                    distinct = "".join(fr"(?!\{n})" for n in names.values())
                    names[token] = len(names) + 1
                    token_pattern = distinct + "([a-z])"
            else:
                token_pattern = re.escape(token)
            pattern.append(token_pattern)
        return re.compile(SPACE.join(pattern))

    variants = [expression(tokens)]
    if structural:
        for i in range(len(tokens) - 4):
            if (tokens[i] == "{" and tokens[i+2] == "+" and tokens[i+4] == "}"
                    and re.fullmatch("[a-z]", tokens[i+1]) and re.fullmatch("[a-z]", tokens[i+3])):
                swapped = tokens.copy()
                swapped[i+1], swapped[i+3] = swapped[i+3], swapped[i+1]
                variants.append(expression(swapped))
                if len(variants) == 5:
                    break
    # Only prefilter on a contiguous run guaranteed to survive normalization.
    anchor = max(("frac" if t in FRACTIONS else t for t in tokens if t.startswith("\\")),
                 key=len, default="")
    return variants, anchor
