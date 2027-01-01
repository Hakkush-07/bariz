module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2002, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h528435p3006277)

## Restatement

Two circles are internally tangent at $A$. For a point $C\ne A$ on
the smaller circle, the tangent at $C$ meets the larger circle at
$D,E$. Line $AC$ meets the larger circle again at $P$.
Prove that $PE$ is tangent to the circumcircle of $ACE$.

## Solution

The homothety centered at $A$ taking the smaller circle to the larger
one takes $C$ to $P$. Thus $CE$ is parallel to the tangent at $P$.
By the tangent-chord theorem in the larger circle,
$\angle PEC=\angle EAP=\angle EAC$. The converse theorem in
the circle through $A,C,E$ now shows that $PE$ is tangent to it.
$\square$

## Formalization

Put $A=(0,0)$, $C=(c,0)$, $P=(p,0)$, $E=(x,y)$. The equations
of the two circles have the form $X^2+Y^2=cX+kY$ and
$X^2+Y^2=pX+tY$. We prove tangency by $PE^2=PA\cdot PC$.
-/

namespace Bariz.Turkey.TST2002.P5

public theorem solution {c p k t x y : ℝ} (hc : 0 < c)
    (homothety : c * t = p * k)
    (tangent : c * (x - c) = k * y)
    (circle : x ^ 2 + y ^ 2 = p * x + t * y) :
    (p - x) ^ 2 + y ^ 2 = p * (p - c) := by
  apply mul_left_cancel₀ hc.ne'
  linear_combination c * circle + y * homothety - p * tangent

end Bariz.Turkey.TST2002.P5
