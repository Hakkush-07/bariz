module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Turkey JBMO Team Selection Test 2012, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h481624p2697895)

## Restatement

Find the greatest real number $M$ such that
$$
a^2+b^2+c^2+3abc\ge M(ab+bc+ca)
$$
for all nonnegative real numbers $a,b,c$ with $a+b+c=4$.

## Solution

**Answer.** $2$.

Taking $(a,b,c)=(2,2,0)$ gives $M\le2$. To prove that $M=2$ works,
suppose without loss of generality that $c\le4/3$. Substituting
$4ab=(4-c)^2-(a-b)^2$, we get
$$
\begin{aligned}
4\big(a^2+b^2+c^2+3abc-2(ab+bc+ca)\big)
&=(4-3c)(a-b)^2+c\big(3(c-2)^2+4\big)\\
&\ge0.
\end{aligned}
$$
This proves the claim. $\square$
-/

namespace Bariz.Turkey.JTST2012.P4

private lemma bound {a b c : ℝ} (h : a + b + c = 4) (hc : 0 ≤ c) (le : 3 * c ≤ 4) :
    2 * (a * b + b * c + c * a) ≤ a ^ 2 + b ^ 2 + c ^ 2 + 3 * a * b * c := by
  have hh : 0 ≤ (4 - 3 * c) * (a - b) ^ 2 + c * (3 * (c - 2) ^ 2 + 4) :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr le) (sq_nonneg _)) (mul_nonneg hc (by positivity))
  linear_combination hh / 4 - c * (3 * (a + b - c) + 4) / 4 * h

public theorem solution : IsGreatest {M : ℝ | ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c →
    a + b + c = 4 → M * (a * b + b * c + c * a) ≤ a ^ 2 + b ^ 2 + c ^ 2 + 3 * a * b * c}
    2 := by
  constructor
  · intro a b c ha hb hc h
    by_cases lc : 3 * c ≤ 4
    · exact bound h hc lc
    by_cases lb : 3 * b ≤ 4
    · linarith only [bound (a := a) (b := c) (by linarith) hb lb]
    linarith only [bound (a := b) (b := c) (by linarith) ha (by linarith)]
  · intro M h
    linarith only [h 2 2 0 (by norm_num) (by norm_num) le_rfl (by norm_num)]

end Bariz.Turkey.JTST2012.P4
