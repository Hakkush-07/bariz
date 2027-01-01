module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Junior Mathematical Olympiad 2001, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h517024p2908484)

## Restatement

A trapezoid $ABCD$ with $AB\parallel CD$ is inscribed in a circle
with center $O$. If $\angle AOD=60^\circ$ and the height of the
trapezoid is $10$, find its area.

## Solution

Since $\angle ABD=\tfrac12\angle AOD=30^\circ$ and the height is $10$,
the projection of $BD$ on $AB$ has length $10\sqrt3$.
The perpendicular bisectors of $AB$ and $CD$ both pass through $O$
and are parallel, so they coincide. Thus the projection has length
$(AB+CD)/2$, and the area is $100\sqrt3$. $\square$

## Formalization

With $O$ the origin, take $A=(-x,a),B=(x,a),C=(y,b),D=(-y,b)$.
The dot product of $OA$ and $OD$ equals half the squared radius.
We derive the length of $BD$ from this and the two circle equations.
-/

namespace Bariz.Turkey.JMO2001.P1

open Real

public theorem solution {x y a b : ℝ} (hx : 0 < x) (hy : 0 < y)
    (height : b - a = 10) (circle : x ^ 2 + a ^ 2 = y ^ 2 + b ^ 2)
    (angle : 2 * (x * y + a * b) = x ^ 2 + a ^ 2) :
    10 * (x + y) = 100 * √3 := by
  have leg : (x - y) ^ 2 + (b - a) ^ 2 = x ^ 2 + a ^ 2 := by
    linear_combination -circle - angle
  have diag : (x + y) ^ 2 + (b - a) ^ 2 = 4 * (b - a) ^ 2 := by
    apply mul_right_cancel₀ (show x ^ 2 + a ^ 2 ≠ 0 by positivity)
    linear_combination -((x + y) ^ 2 + (b - a) ^ 2) * leg +
      ((x - y) * (x + y) + (b - a) * (a + b) - 2 * (b - a) ^ 2) * circle
  have h : (x + y) ^ 2 = (10 * √3) ^ 2 := by
    rw [height] at diag
    rw [mul_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    linarith
  have hz := sqrt_nonneg 3
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with e | e <;> linarith

end Bariz.Turkey.JMO2001.P1
