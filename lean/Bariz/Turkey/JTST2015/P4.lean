module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Turkey JBMO Team Selection Test 2015, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1220225p6097322)

## Restatement

Let $a,b,c$ be positive real numbers satisfying $a^2+b^2+c^2+2abc\le1$.
Prove that
$$
\frac1a+\frac1b+\frac1c\ge\frac ab+\frac bc+\frac ca+2(a+b+c).
$$

## Solution

Since $b^2+c^2\ge2bc$, we have
$$
(1+a)(a+2bc-1)=a^2+2bc+2abc-1\le0.
$$
Thus $1\ge a+2bc$. Dividing by $b$ gives
$\frac1b\ge\frac ab+2c$. Adding this and the two cyclic inequalities
gives the result. $\square$
-/

namespace Bariz.Turkey.JTST2015.P4

private lemma term {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : a ^ 2 + b ^ 2 + c ^ 2 + 2 * a * b * c ≤ 1) :
    a / b + 2 * c ≤ 1 / b := by
  rw [← le_sub_iff_add_le', ← sub_div, le_div_iff₀ hb]
  apply le_of_mul_le_mul_left _ (add_pos one_pos ha)
  linarith [sq_nonneg (b - c)]

public theorem solution {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : a ^ 2 + b ^ 2 + c ^ 2 + 2 * a * b * c ≤ 1) :
    a / b + b / c + c / a + 2 * (a + b + c) ≤ 1 / a + 1 / b + 1 / c := by
  linarith [term (c := c) ha hb h, term (c := a) hb hc (by linarith),
    term (c := b) hc ha (by linarith)]

end Bariz.Turkey.JTST2015.P4
