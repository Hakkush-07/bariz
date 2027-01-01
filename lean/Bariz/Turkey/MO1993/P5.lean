module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Mathematical Olympiad 1993, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h116382p661114)

## Restatement

Show how to construct, using a straightedge and compass, a line
through a vertex of a convex quadrilateral which bisects its area.

## Solution

Draw $BD$. Interchange $A,C$ if necessary so that $A$ is at least
as far from $BD$ as $C$ is. The parallel to $BD$ through $C$ meets
the extension of $AB$ beyond $B$ at $E$. Since $BE\le BA$, the
midpoint $F$ of $AE$ lies on $AB$. Draw $DF$.

Indeed, $[EBD]=[CBD]$ by equal heights. Thus $[ADE]=[ABCD]$,
and the median $DF$ cuts off $[ADF]=[ABCD]/2$. $\square$

## Formalization

Put $B=(0,0)$, $D=(1,0)$, $A=(x,a)$ and $C=(y,-c)$ with
$a\ge c>0$. Construct $E=tA$ by the parallel and $F=fA$ by the
midpoint operation. The last equality compares twice the areas.
-/

namespace Bariz.Turkey.MO1993.P5

public theorem solution {a c : ℝ} (hc : 0 < c) (order : c ≤ a) :
    ∃ t f : ℝ, t * a = -c ∧ 2 * f = 1 + t ∧ 0 ≤ f ∧ f < 1 ∧
      (1 - f) * a = (a + c) / 2 := by
  have ha := lt_of_lt_of_le hc order
  let t := -c / a
  have par : t * a = -c := div_mul_cancel₀ _ ha.ne'
  refine ⟨t, (1 + t) / 2, par, by ring, ?_, ?_, ?_⟩
  · apply nonneg_of_mul_nonneg_left _ ha
    linarith
  · apply (mul_lt_mul_iff_left₀ ha).mp
    linarith
  · linear_combination -par / 2

end Bariz.Turkey.MO1993.P5
