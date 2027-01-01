module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Junior Mathematical Olympiad 2009, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h517363p2910526)

## Restatement

The two tangents from a point $A$ outside a circle with center $O$
touch the circle at $B,C$. Let $BD$ be a diameter, $E=CD\cap AB$
and $F=AD\cap OE$. Find $AF/FD$.

## Solution

Since $AB=AC$ and $OB=OC$, we have $AO\perp BC$. Also $CD\perp BC$
since $BD$ is a diameter. Thus $AO\parallel ED$. As $O$ is the
midpoint of $BD$, $A$ is the midpoint of $BE$. Now $AD$ and $EO$
are medians of triangle $EBD$, so $F$ is its centroid and
$AF/FD=1/2$. $\square$

## Formalization

Take $B=(0,0)$, $O=(0,1)$, $D=(0,2)$, $A=(a,0)$ and $E=(e,0)$.
Write $C=(x,y)$ and $F=(1-t)A+tD$.
-/

namespace Bariz.Turkey.JMO2009.P1

public theorem solution {a e x y t : ℝ} (ha : 0 < a) (hy : 0 < y)
    (circle : x ^ 2 + (y - 1) ^ 2 = 1)
    (tangent : (a - x) * x - y * (y - 1) = 0) (cd : e * (2 - y) = 2 * x)
    (oe : (1 - t) * a = e * (1 - 2 * t)) :
    0 < t ∧ t < 1 ∧ t / (1 - t) = 1 / 2 := by
  have xy : a * x = y := by linear_combination circle + tangent
  have h : x ≠ 0 := right_ne_zero_of_mul (xy.trans_ne hy.ne')
  have par : a * (2 - y) = x := by
    apply mul_right_cancel₀ h
    linear_combination (2 - y) * xy - circle
  have mid : e = 2 * a := by
    apply mul_right_cancel₀ (right_ne_zero_of_mul (par.trans_ne h))
    linear_combination cd - 2 * par
  rw [mid] at oe
  have : t = 1 / 3 := by
    apply mul_right_cancel₀ ha.ne'
    linear_combination oe / 3
  rw [this]
  norm_num

end Bariz.Turkey.JMO2009.P1
