from enum import Enum

class ObjType(Enum):
    P = "P"
    L = "L"
    C = "C"

class PatternPart:
    def __init__(self, literal=None, expected_type=None):
        self.literal = literal
        self.expected_type = expected_type

    @property
    def is_placeholder(self) -> bool:
        return self.expected_type is not None

class Rule:
    def __init__(self, name, return_types, pattern, arg_order=None):
        self.name = name
        self.return_types = return_types
        self.pattern = pattern
        self.arg_order = arg_order

def lit(token: str) -> PatternPart:
    return PatternPart(literal=token.lower())

def ph(expected_type: ObjType) -> PatternPart:
    return PatternPart(expected_type=expected_type)

def get_rules() -> list[Rule]:
    return [
        Rule('triangle', [ObjType.P, ObjType.P, ObjType.P], [lit('triangle')]),
        Rule('unit_circle', [ObjType.C], [lit('unit'), lit('circle')]),
        Rule('random_point_on_circle', [ObjType.P], [lit('random'), lit('point'), lit('on'), lit('circle'), ph(ObjType.C)]),
        Rule('random_point_on_unit_circle', [ObjType.P], [lit('random'), lit('point'), lit('on'), lit('unit'), lit('circle')]),
        Rule('random_point_on_segment', [ObjType.P], [lit('random'), lit('point'), lit('on'), lit('line'), lit('segment'), ph(ObjType.P), ph(ObjType.P)]),
        Rule('random_point_on_arc', [ObjType.P], [lit('random'), lit('point'), lit('on'), lit('arc'), ph(ObjType.P), ph(ObjType.P), lit('of'), lit('circle'), ph(ObjType.C)], arg_order=[2, 0, 1]),
        Rule('random_point', [ObjType.P], [lit('random'), lit('point')]),
        Rule('random_line', [ObjType.L], [lit('random'), lit('line')]),
        Rule('random_circle', [ObjType.C], [lit('random'), lit('circle')]),
        Rule('random_triangle_on_circle', [ObjType.P, ObjType.P, ObjType.P], [lit('random'), lit('triangle'), lit('on'), lit('circle'), ph(ObjType.C)]),
        Rule('random_triangle_on_unit_circle', [ObjType.P, ObjType.P, ObjType.P], [lit('random'), lit('triangle'), lit('on'), lit('unit'), lit('circle')]),
        Rule('random_nice_triangle', [ObjType.P, ObjType.P, ObjType.P], [lit('random'), lit('nice'), lit('triangle')]),
        Rule('random_line_through_point', [ObjType.L], [lit('random'), lit('line'), lit('through'), lit('point'), ph(ObjType.P)]),
        Rule('center', [ObjType.P], [lit('center'), lit('of'), ph(ObjType.C)]),
        Rule('midpoint', [ObjType.P], [lit('midpoint'), lit('of'), ph(ObjType.P), ph(ObjType.P)]),
        Rule('line', [ObjType.L], [lit('line'), ph(ObjType.P), ph(ObjType.P)]),
        Rule('perpendicular_bisector', [ObjType.L], [lit('perpendicular'), lit('bisector'), lit('of'), ph(ObjType.P), ph(ObjType.P)]),
        Rule('circle_diameter', [ObjType.C], [lit('circle'), lit('with'), lit('diameter'), ph(ObjType.P), ph(ObjType.P)]),
        Rule('reflection_pp', [ObjType.P], [lit('reflection'), lit('of'), ph(ObjType.P), lit('over'), ph(ObjType.P)]),
        Rule('perpendicular_through', [ObjType.L], [lit('line'), lit('through'), ph(ObjType.P), lit('perpendicular'), lit('to'), ph(ObjType.P), ph(ObjType.P)], arg_order=[0, 1]),
        Rule('circle_centered', [ObjType.C], [lit('circle'), lit('centered'), ph(ObjType.P), lit('through'), ph(ObjType.P)]),
        Rule('reflection_pl', [ObjType.P], [lit('reflection'), lit('of'), ph(ObjType.P), lit('over'), ph(ObjType.L)]),
        Rule('foot', [ObjType.P], [lit('foot'), lit('of'), ph(ObjType.P), lit('on'), ph(ObjType.L)]),
        Rule('perpendicular_line', [ObjType.L], [lit('line'), lit('through'), ph(ObjType.P), lit('perpendicular'), lit('to'), ph(ObjType.L)]),
        Rule('parallel_line', [ObjType.L], [lit('line'), lit('through'), ph(ObjType.P), lit('parallel'), lit('to'), ph(ObjType.L)]),
        Rule('tangent_points', [ObjType.P, ObjType.P], [lit('touch'), lit('points'), lit('of'), lit('tangents'), lit('from'), ph(ObjType.P), lit('to'), ph(ObjType.C)]),
        Rule('tangent_lines', [ObjType.L, ObjType.L], [lit('tangent'), lit('lines'), lit('from'), ph(ObjType.P), lit('to'), ph(ObjType.C)]),
        Rule('tangent_line', [ObjType.L], [lit('line'), lit('through'), ph(ObjType.P), lit('tangent'), lit('to'), ph(ObjType.C)]),
        Rule('polar', [ObjType.L], [lit('polar'), lit('line'), lit('of'), ph(ObjType.P), lit('wrt'), ph(ObjType.C)]),
        Rule('intersection_ll', [ObjType.P], [lit('intersection'), lit('of'), ph(ObjType.L), lit('and'), ph(ObjType.L)]),
        Rule('angle_bisector', [ObjType.L], [lit('angle'), lit('bisector'), lit('of'), ph(ObjType.L), lit('and'), ph(ObjType.L)]),
        Rule('angle_bisector2', [ObjType.L], [lit('angle'), lit('bisector'), lit('of'), ph(ObjType.L), lit('and'), ph(ObjType.L), lit('other')]),
        Rule('reflection_ll', [ObjType.L], [lit('reflection'), lit('of'), ph(ObjType.L), lit('over'), ph(ObjType.L)]),
        Rule('intersections_lc', [ObjType.P, ObjType.P], [lit('intersection'), lit('points'), lit('of'), ph(ObjType.L), lit('and'), ph(ObjType.C)]),
        Rule('intersection_lc', [ObjType.P], [lit('tangent'), lit('point'), lit('of'), ph(ObjType.L), lit('and'), ph(ObjType.C)]),
        Rule('tangent_point', [ObjType.P], [lit('tangent'), lit('point'), lit('of'), ph(ObjType.L), lit('and'), ph(ObjType.C)]),
        Rule('pole', [ObjType.P], [lit('pole'), lit('point'), lit('of'), ph(ObjType.L), lit('wrt'), ph(ObjType.C)]),
        Rule('intersections_cc', [ObjType.P, ObjType.P], [lit('intersection'), lit('points'), lit('of'), ph(ObjType.C), lit('and'), ph(ObjType.C)]),
        Rule('intersection_cc', [ObjType.P], [lit('tangent'), lit('point'), lit('of'), ph(ObjType.C), lit('and'), ph(ObjType.C)]),
        Rule('radical_axis', [ObjType.L], [lit('radical'), lit('axis'), lit('of'), ph(ObjType.C), lit('and'), ph(ObjType.C)]),
        Rule('tangent_points_external', [ObjType.P, ObjType.P, ObjType.P, ObjType.P], [lit('external'), lit('tangent'), lit('points'), lit('of'), ph(ObjType.C), lit('and'), ph(ObjType.C)]),
        Rule('tangent_points_internal', [ObjType.P, ObjType.P, ObjType.P, ObjType.P], [lit('internal'), lit('tangent'), lit('points'), lit('of'), ph(ObjType.C), lit('and'), ph(ObjType.C)]),
        Rule('tangent_intersection_external', [ObjType.P], [lit('intersection'), lit('of'), lit('external'), lit('tangents'), lit('of'), ph(ObjType.C), lit('and'), ph(ObjType.C)]),
        Rule('tangent_intersection_internal', [ObjType.P], [lit('intersection'), lit('of'), lit('internal'), lit('tangents'), lit('of'), ph(ObjType.C), lit('and'), ph(ObjType.C)]),
        Rule('tangent_lines_external', [ObjType.L, ObjType.L], [lit('external'), lit('tangents'), lit('of'), ph(ObjType.C), lit('and'), ph(ObjType.C)]),
        Rule('tangent_lines_internal', [ObjType.L, ObjType.L], [lit('internal'), lit('tangents'), lit('of'), ph(ObjType.C), lit('and'), ph(ObjType.C)]),
        Rule('internal_angle_bisector', [], [lit('internal'), lit('angle'), lit('bisector'), lit('of'), lit('angle'), ph(ObjType.P), ph(ObjType.P), ph(ObjType.P)], arg_order=[1, 0, 2]),
        Rule('external_angle_bisector', [ObjType.L], [lit('external'), lit('angle'), lit('bisector'), lit('of'), lit('angle'), ph(ObjType.P), ph(ObjType.P), ph(ObjType.P)], arg_order=[1, 0, 2]),
        Rule('altitude', [ObjType.L], [lit('altitude'), lit('from'), ph(ObjType.P), lit('to'), ph(ObjType.P), ph(ObjType.P)]),
        Rule('median', [ObjType.L], [lit('median'), lit('from'), ph(ObjType.P), lit('to'), ph(ObjType.P), ph(ObjType.P)]),
        Rule('foot_ppp', [ObjType.P], [lit('foot'), lit('from'), ph(ObjType.P), lit('to'), ph(ObjType.P), ph(ObjType.P)]),
        Rule('circumcenter', [ObjType.P], [lit('circumcenter'), lit('of'), ph(ObjType.P), ph(ObjType.P), ph(ObjType.P)]),
        Rule('circumcircle', [ObjType.C], [lit('circumcircle'), lit('of'), ph(ObjType.P), ph(ObjType.P), ph(ObjType.P)]),
        Rule('incenter', [ObjType.P], [lit('incenter'), lit('of'), ph(ObjType.P), ph(ObjType.P), ph(ObjType.P)]),
        Rule('incircle', [ObjType.C], [lit('incircle'), lit('of'), ph(ObjType.P), ph(ObjType.P), ph(ObjType.P)]),
        Rule('excenter', [ObjType.P], [lit('<a>-excenter'), lit('of'), ph(ObjType.P), ph(ObjType.P), ph(ObjType.P)], arg_order=[0, 1, 2]),
        Rule('excircle', [ObjType.C], [lit('<a>-excircle'), lit('of'), ph(ObjType.P), ph(ObjType.P), ph(ObjType.P)], arg_order=[0, 1, 2]),
        Rule('orthocenter', [ObjType.P], [lit('orthocenter'), lit('of'), ph(ObjType.P), ph(ObjType.P), ph(ObjType.P)]),
        Rule('centroid', [ObjType.P], [lit('centroid'), lit('of'), ph(ObjType.P), ph(ObjType.P), ph(ObjType.P)]),
        Rule('second_intersection_plc', [ObjType.P], [lit('intersection'), lit('of'), ph(ObjType.L), lit('and'), ph(ObjType.C), lit('other'), lit('than'), ph(ObjType.P)], arg_order=[2, 0, 1]),
        Rule('second_intersection_pcc', [ObjType.P], [lit('intersection'), lit('of'), ph(ObjType.C), lit('and'), ph(ObjType.C), lit('other'), lit('than'), ph(ObjType.P)], arg_order=[2, 0, 1]),
        Rule('midpoint_of_arc', [ObjType.P], [lit('midpoint'), lit('of'), lit('arc'), ph(ObjType.P), ph(ObjType.P), lit('of'), lit('circle'), ph(ObjType.C)]),
    ]
