module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey Junior Mathematical Olympiad 2017, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1560864p9543071)

## Restatement

Let $a>b>1$ be real numbers satisfying
$$
(ab+1)^2+(a+b)^2\le 2(a+b)(a^2-ab+b^2+1).
$$
Find the minimum possible value of $\dfrac{\sqrt{a-b}}{b-1}$.

## Solution

**Answer.** $\dfrac{\sqrt2}{2}$.

Factoring the difference of the two sides gives
$$
(a^2-2b+1)(2a-b^2-1)\ge0.
$$
The first factor is $(a-1)^2+2(a-b)>0$. Thus $2(a-b)\ge(b-1)^2$,
so $\sqrt{a-b}/(b-1)\ge\sqrt2/2$. Equality holds for $(a,b)=(5,3)$.
$\square$
-/

namespace Bariz.Turkey.JMO2017.P4

open Real

public theorem solution :
    IsLeast {t : ℝ | ∃ a b : ℝ, a > b ∧ b > 1 ∧
      (a * b + 1) ^ 2 + (a + b) ^ 2 ≤ 2 * (a + b) * (a ^ 2 - a * b + b ^ 2 + 1) ∧
      t = √(a - b) / (b - 1)} (√2 / 2) := by
  constructor
  · exact ⟨5, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  rintro t ⟨a, b, ha, hb, h, rfl⟩
  have hpos : 0 < a ^ 2 - 2 * b + 1 := by linarith [sq_nonneg (a - 1)]
  have hprod : 0 ≤ (a ^ 2 - 2 * b + 1) * (2 * a - b ^ 2 - 1) := by linarith
  have hbound := nonneg_of_mul_nonneg_right hprod hpos
  apply (le_div_iff₀ (sub_pos.mpr hb)).mpr
  apply (sq_le_sq₀ (by have := sub_pos.mpr hb; positivity) (sqrt_nonneg _)).mp
  rw [sq_sqrt (sub_nonneg.mpr ha.le), mul_pow, div_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  linarith

end Bariz.Turkey.JMO2017.P4
