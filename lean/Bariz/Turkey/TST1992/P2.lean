module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 1992, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h396513p2204956)

## Restatement

The perpendicular from $B$ to $AC$ in triangle $ABC$ has foot $E$
and meets the circumcircle again at $D$. Let $F$ be the foot of
the perpendicular from $D$ to $BC$ and $O$ the circumcenter.
Prove that $BO\perp EF$.

## Solution

Take $B$ as the origin and $BD$ as the vertical axis. Write
$D=(0,d)$, $E=(0,e)$, $C=(c,e)$ and $F=tC$.
Since $DF\perp BC$, we have $t|C|^2=de$.
The perpendicular bisectors of $BC$ and $BD$ give
$2O\cdot C=|C|^2$ and $2O\cdot E=de$. Thus
$2O\cdot(F-E)=t|C|^2-de=0$, as desired. $\square$
-/

namespace Bariz.Turkey.TST1992.P2

public theorem solution {c d e t x y : ℝ} (hd : d ≠ 0)
    (oc : (x - c) ^ 2 + (y - e) ^ 2 = x ^ 2 + y ^ 2)
    (od : x ^ 2 + (y - d) ^ 2 = x ^ 2 + y ^ 2)
    (foot : t * c * c + (t * e - d) * e = 0) :
    x * (t * c) + y * (t * e - e) = 0 := by
  have mid : 2 * y = d := by
    apply mul_left_cancel₀ hd
    linear_combination -od
  linear_combination (foot - t * oc - e * mid) / 2

end Bariz.Turkey.TST1992.P2
