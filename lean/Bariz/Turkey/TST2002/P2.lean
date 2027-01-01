module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2002, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h528434p3006274)

## Restatement

The internal bisectors of $\angle ABC$ and $\angle BCA$ meet $AC$
and $AB$ at $D$ and $E$, respectively. They meet each other at $X$.
Given that $BX=\sqrt3\,XD$ and $XE=(\sqrt3-1)XC$, find the angles
of $ABC$.

## Solution

Put $a=BC$, $b=CA$ and $c=AB$. The angle bisector theorem in
$BCD$ and $BCE$ gives
$$
\frac{BX}{XD}=\frac{BC}{CD}=\frac{a+c}b,\qquad
\frac{XE}{XC}=\frac{BE}{BC}=\frac{c}{a+b},
$$
where we used the same theorem in $ABC$ for $CD,BE$.
Thus $a+c=\sqrt3\,b$ and $c=(\sqrt3-1)(a+b)$. Subtracting gives
$b=\sqrt3\,a$, whence $c=2a$. Conversely these lengths give both
ratios. The angles are therefore $30^\circ,60^\circ,90^\circ$
at $A,B,C$, respectively. $\square$
-/

namespace Bariz.Turkey.TST2002.P2

open Real

/-- The side ratios 1 : √3 : 2 characterize the required angles. -/
public theorem solution {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ((a + c) / b = √3 ∧ c / (a + b) = √3 - 1) ↔ b = √3 * a ∧ c = 2 * a := by
  have sq := sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  rw [div_eq_iff hb.ne', div_eq_iff (add_pos ha hb).ne']
  constructor
  · rintro ⟨h, k⟩
    have e : b = √3 * a := by linear_combination k - h
    exact ⟨e, by linear_combination h + √3 * e + a * sq⟩
  · rintro ⟨rfl, rfl⟩
    constructor <;> linear_combination -a * sq

end Bariz.Turkey.TST2002.P2
