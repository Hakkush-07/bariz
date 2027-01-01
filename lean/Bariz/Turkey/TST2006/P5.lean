module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2006, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h87126p508188)

## Restatement

Let $Q$ lie on the circle with diameter $AB$, away from $A,B$, and
let $H$ be its projection on $AB$. The circle with center $Q$ and radius
$QH$ meets the first circle at $C,D$. Prove that $CD$ bisects $QH$.

## Solution

Let $M$ be the midpoint of $QH$, and let $O$ be the midpoint of $AB$.
The power of $M$ with respect to the first circle is
$$
OM^2-OQ^2=HM^2-HQ^2=QM^2-QH^2.
$$
This is also its power with respect to the second circle. Thus $M$
lies on the radical axis $CD$. $\square$

## Formalization

Take $H=(0,0)$, $Q=(0,h)$ and $O=(a,0)$. We verify that the two
intersections are collinear with $(0,h/2)$.
-/

namespace Bariz.Turkey.TST2006.P5

@[expose] public def Common (a h x y : ℝ) :=
  (x - a) ^ 2 + y ^ 2 = a ^ 2 + h ^ 2 ∧ x ^ 2 + (y - h) ^ 2 = h ^ 2

private lemma axis {a h x y : ℝ} (pt : Common a h x y) :
    h * (y - h / 2) = a * x := by
  linear_combination (pt.1 - pt.2) / 2

public theorem solution {a h x y u v : ℝ} (hh : 0 < h)
    (c : Common a h x y) (d : Common a h u v) :
    x * (v - h / 2) = u * (y - h / 2) := by
  apply mul_left_cancel₀ hh.ne'
  linear_combination x * axis d - u * axis c

end Bariz.Turkey.TST2006.P5
