from sys import argv

from egfd.exceptions import GFDException, FigureException
from egfd.functions import (
    construction_functions,
    properties,
    cc,
    distance_pp,
    is_lc,
    is_parallel,
    is_pc,
    is_pl,
    is_tangent,
    lc,
    pc,
)
from egfd.objects import Circle, Line, Point
from egfd.rules import ObjType, Rule, get_rules

PRECONDITIONS = {
    "random_point_on_arc": ("a and b to be on s", lambda s, a, b: is_pc(a, s) and is_pc(b, s)),
    "tangent_points": ("a to be outside of s", lambda a, s: pc(a, s) == 1),
    "tangent_lines": ("a to be outside of s", lambda a, s: pc(a, s) == 1),
    "tangent_line": ("a to be on s", lambda a, s: is_pc(a, s)),
    "polar": ("a to not be center of s", lambda a, s: distance_pp(a, s.o) > 1e-5),
    "intersection_ll": ("u and v to not be parallel", lambda u, v: not is_parallel(u, v)),
    "intersections_lc": ("u and s to intersect", lambda u, s: lc(u, s) == -1),
    "intersection_lc": ("u and s to be tangent", lambda u, s: is_lc(u, s)),
    "tangent_point": ("u and s to be tangent", lambda u, s: is_lc(u, s)),
    "pole": ("u to not pass through center of s", lambda u, s: not is_pl(s.o, u)),
    "intersections_cc": ("s and t to intersect", lambda s, t: cc(s, t) == -1),
    "intersection_cc": ("s and t to be tangent", lambda s, t: is_tangent(s, t)),
    "second_intersection_plc": (
        "a to be on u and s, requires u and s to intersect",
        lambda a, u, s: is_pl(a, u) and is_pc(a, s) and lc(u, s) <= 0,
    ),
    "second_intersection_pcc": (
        "a to be on s and t, requires s and t to intersect",
        lambda a, s, t: is_pc(a, s) and is_pc(a, t) and cc(s, t) <= 0,
    ),
    "midpoint_of_arc": ("a and b to be on s", lambda a, b, s: is_pc(a, s) and is_pc(b, s)),
}

class Figure:
    """
    represents the figure
    """
    def __init__(self):
        self.line_counter = 0
        self.input_file = None
        self.objects = {}
        self.aux_counter = 0
        self.rules = get_rules()

    def interpret(self, filename):
        """starting point"""
        self.interpret_file(filename)
        with open(f"{filename[:-5]}.asy", "w") as file:
            file.write(self.asy())

    def interpret_file(self, filename):
        """interprets an egfd file"""
        self.input_file = filename
        with open(filename, "r") as file:
            for line in file.read().splitlines():
                self.line_counter += 1
                self.interpret_line(line)
    
    def interpret_content(self, code):
        """interprets an egfd code"""
        self.input_file = "main"
        for line in code.splitlines():
            self.line_counter += 1
            self.interpret_line(line)

    def interpret_line(self, line):
        """interprets an egfd line"""
        tokens = line.split()
        if not tokens or tokens[0] == "#":
            return
        tokens = [t for t in tokens if not (t.islower() and t in {"a", "an", "the"})]
        if tokens[0] == "?":
            self.interpret_check(tokens[1:])
        else:
            self.interpret_construction(tokens)

    def interpret_check(self, tokens):
        """interprets a check statement in an egfd line"""
        raise NotImplementedError("EGFD interpret_check is not implemented yet")

    def interpret_construction(self, tokens):
        """interprets a construction line in an egfd file"""
        if tokens[0] == "let":
            if "be" not in tokens:
                raise GFDException("use 'be' in a construction line with 'let'", self.input_file, self.line_counter)
            be_index = tokens.index("be")
            variables = tokens[1:be_index]
            expression = tokens[be_index + 1:]
        else:
            if "is" not in tokens:
                raise GFDException("use 'is' in a construction line without 'let'", self.input_file, self.line_counter)
            is_index = tokens.index("is")
            variables = tokens[:is_index]
            expression = tokens[is_index + 1:]
        if not variables:
            raise GFDException("missing variables in a construction line", self.input_file, self.line_counter)
        if not expression:
            raise GFDException("missing expression in a construction line", self.input_file, self.line_counter)

        expr = self.interpret_expression(expression)
        outputs = self.evaluate_expression(expr, include_aux=False)
        if len(variables) != len(outputs):
            raise GFDException(
                "variables and expression return counts do not match",
                self.input_file,
                self.line_counter,
            )
        for name, obj in zip(variables, outputs):
            if name in self.objects:
                raise GFDException(f"{name} is already defined", self.input_file, self.line_counter)
            obj.name = name
            self.objects[name] = obj

    def interpret_expression(self, tokens):
        """interprets an egfd expression"""
        expr, rest = self.parse_expression(tokens, expected_type=None)
        if rest:
            raise GFDException(
                f"unused tokens in expression: {' '.join(rest)}",
                self.input_file,
                self.line_counter,
            )
        return expr

    def parse_expression(self, tokens, expected_type):
        """parses an egfd expression and returns (Expression, remaining tokens)"""
        if not tokens:
            raise GFDException("empty expression", self.input_file, self.line_counter)

        candidates = []
        failures = []

        if tokens[0] in self.objects:
            obj_type = obj_to_type(self.objects[tokens[0]])
            if expected_type is None or obj_type == expected_type:
                candidates.append(Expression([obj_type], " ".join(tokens[:1]), 1, kind="var", value=tokens[0]))

        for rule in self.rules:
            if expected_type is not None:
                if len(rule.return_types) != 1 or rule.return_types[0] != expected_type:
                    continue
            else:
                if not rule.return_types:
                    continue
            expr, failure = self.try_match_rule(rule, tokens)
            if expr is not None:
                candidates.append(expr)
            elif failure is not None:
                failures.append(failure)

        if not candidates:
            detail = ""
            if failures:
                best = max(failures, key=lambda f: f.index)
                detail = f" (rule '{best.rule_name}' failed at token {best.index + 1}: '{best.token}')"
            raise GFDException(
                f"expression does not match any format{detail}",
                self.input_file,
                self.line_counter,
            )

        best = max(candidates, key=lambda c: c.consumed)
        return best, tokens[best.consumed :]

    def try_match_rule(self, rule, tokens):
        idx = 0
        children = []
        for part in rule.pattern:
            if part.is_placeholder:
                try:
                    child, rest = self.parse_expression(tokens[idx:], expected_type=part.expected_type)
                except GFDException:
                    token = tokens[idx] if idx < len(tokens) else "<end>"
                    return None, RuleMatchFailure(rule.name, idx, token)
                children.append(child)
                idx += child.consumed
                continue
            if idx >= len(tokens) or tokens[idx].lower() != part.literal:
                token = tokens[idx] if idx < len(tokens) else "<end>"
                return None, RuleMatchFailure(rule.name, idx, token)
            idx += 1
        return Expression(rule.return_types, " ".join(tokens[:idx]), idx, kind="call", value=rule, children=children), None

    def evaluate_expression(self, expr, include_aux):
        """evaluates a parsed expression into objects"""
        if expr.kind == "var":
            return [self.objects[expr.value]]
        if expr.kind != "call":
            raise GFDException("unknown expression kind", self.input_file, self.line_counter)
        args = []
        for child in expr.children:
            args.extend(self.evaluate_expression(child, include_aux=True))
        rule = expr.value
        if rule.name not in construction_functions:
            raise GFDException(f"no construction function {rule.name}", self.input_file, self.line_counter)
        if rule.arg_order is not None:
            args = [args[i] for i in rule.arg_order]
        if rule.name in PRECONDITIONS:
            text, check = PRECONDITIONS[rule.name]
            if not check(*args):
                raise GFDException(f"precondition failed: {text}", self.input_file, self.line_counter)
        try:
            result = construction_functions[rule.name](*args)
        except FigureException as e:
            raise GFDException(e.message, self.input_file, self.line_counter)
        results = list(result) if isinstance(result, tuple) else [result]
        if include_aux:
            for obj in results:
                if not obj.name:
                    self.aux_counter += 1
                    obj.name = f"o_{self.aux_counter}"
                if obj.name not in self.objects:
                    self.objects[obj.name] = obj
        return results

    def asy(self) -> str:
        """asy string of the figure"""
        plc = {"p": True, "l": False, "c": False}
        sorted_objects = sorted(self.objects.values(), key=lambda obj: obj.criteria())
        for obj in sorted_objects:
            if obj.order == 0:
                obj.set_dir(properties, sorted_objects)
            if obj.order == 1:
                obj.set_lm_rm(properties, sorted_objects)
        definitions = "\n".join([obj.asy_definition() for obj in sorted_objects])
        draws = "\n".join([obj.asy_draw(plc) for obj in sorted_objects])
        content = definitions + "\n\n" + draws
        with open("egfd/template.asy", "r") as file:
            template = file.read().replace("FIGURE", content)
        return template


class Expression:
    """parsed expression"""

    def __init__(self, return_types, repr_text, consumed, kind, value, children=None):
        self.return_types = return_types
        self.repr = repr_text
        self.consumed = consumed
        self.kind = kind
        self.value = value
        self.children = children or []


class RuleMatchFailure:
    """failed rule match location"""

    def __init__(self, rule_name, index, token):
        self.rule_name = rule_name
        self.index = index
        self.token = token


def obj_to_type(obj):
    if isinstance(obj, Point):
        return ObjType.P
    if isinstance(obj, Line):
        return ObjType.L
    if isinstance(obj, Circle):
        return ObjType.C
    raise GFDException("unknown object type")

if __name__ == "__main__":
    if len(argv) < 2 or not argv[1].endswith(".egfd"):
        raise GFDException("need a .egfd file")
    filename = argv[1]
    figure = Figure()
    figure.interpret(filename)
