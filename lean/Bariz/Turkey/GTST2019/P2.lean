module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Bounds.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey EGMO Team Selection Test 2019, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1959135p13542666)

## Restatement

Let $a,b,c$ be positive real numbers such that $abc=1$, $a+b+c=5$ and
$$
(ab+2a+2b-9)(bc+2b+2c-9)(ca+2c+2a-9)\ge0.
$$
Find the minimum value of $\frac1a+\frac1b+\frac1c$.

## Solution

**Answer.** $5$.

Since $abc=1$ and $a+b+c=5$, we have
$$
ab+2a+2b-9=ab+1-2c=(1-c)(ab+2).
$$
Factoring the other two terms similarly and canceling the positive factors gives
$$
0\le(1-a)(1-b)(1-c)=ab+bc+ca-(a+b+c).
$$
Thus $1/a+1/b+1/c=bc+ca+ab\ge5$.
Equality holds for $(a,b,c)=(1,2+\sqrt3,2-\sqrt3)$. $\square$
-/

namespace Bariz.Turkey.GTST2019.P2

private lemma reciprocals {a b c : ℝ} (prod : a * b * c = 1) :
    1 / a + 1 / b + 1 / c = b * c + c * a + a * b := by
  have part (x y : ℝ) (h : y * x = 1) : 1 / x = y :=
    (div_eq_iff (right_ne_zero_of_mul (h.trans_ne one_ne_zero))).mpr h.symm
  rw [part a (b * c) (by linarith), part b (c * a) (by linarith), part c (a * b) prod]

private lemma bound {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (prod : a * b * c = 1) (sum : a + b + c = 5)
    (h : 0 ≤ (a * b + 2 * a + 2 * b - 9) * (b * c + 2 * b + 2 * c - 9) *
      (c * a + 2 * c + 2 * a - 9)) : 5 ≤ 1 / a + 1 / b + 1 / c := by
  have fact : 0 ≤ (1 - a) * (1 - b) * (1 - c) := by
    apply nonneg_of_mul_nonneg_right _ (show 0 < (a * b + 2) * (b * c + 2) * (c * a + 2) by
      positivity)
    rw [show a * b + 2 * a + 2 * b - 9 = (1 - c) * (a * b + 2) by linarith,
        show b * c + 2 * b + 2 * c - 9 = (1 - a) * (b * c + 2) by linarith,
        show c * a + 2 * c + 2 * a - 9 = (1 - b) * (c * a + 2) by linarith] at h
    convert h using 1
    ring
  rw [reciprocals prod]
  linarith

public theorem solution :
    IsLeast {s : ℝ | ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a * b * c = 1 ∧
      a + b + c = 5 ∧ 0 ≤ (a * b + 2 * a + 2 * b - 9) * (b * c + 2 * b + 2 * c - 9) *
        (c * a + 2 * c + 2 * a - 9) ∧ 1 / a + 1 / b + 1 / c = s} 5 := by
  constructor
  · have sq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    have prod : 1 * (2 + Real.sqrt 3) * (2 - Real.sqrt 3) = 1 := by linarith
    refine ⟨1, 2 + Real.sqrt 3, 2 - Real.sqrt 3, one_pos, by positivity, ?_, prod, ?_, ?_, ?_⟩
    · nlinarith
    · ring
    · rw [show (2 + Real.sqrt 3) * (2 - Real.sqrt 3) + 2 * (2 + Real.sqrt 3) +
          2 * (2 - Real.sqrt 3) - 9 = 0 by linarith, mul_zero, zero_mul]
    · rw [reciprocals prod]
      linarith
  · rintro _ ⟨a, b, c, ha, hb, hc, prod, sum, h, rfl⟩
    exact bound ha hb hc prod sum h

end Bariz.Turkey.GTST2019.P2
