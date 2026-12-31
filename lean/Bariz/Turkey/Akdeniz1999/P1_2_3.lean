module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Akdeniz University Mathematical Olympiad 1999, High Schools 1 and 2, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1192220p5819808)

## Restatement

Let $a,b,c,d$ be positive real numbers. Prove that
$$
\frac{1}{a+b+c+d}\le \frac1{64}\left(\frac1a+\frac1b+\frac4c+\frac{16}d\right).
$$

## Solution

By Cauchy–Schwarz,
$$
(a+b+c+d)\left(\frac1a+\frac1b+\frac4c+\frac{16}d\right)
\ge(1+1+2+4)^2=64.
$$
Equality holds when $a:b:c:d=1:1:2:4$. $\square$
-/

namespace Bariz.Turkey.Akdeniz1999.P1_2_3

/-- Sum these estimates with r equal to the sum of the weights divided by
the sum of the denominators to obtain Cauchy–Schwarz in Engel form. -/
private lemma estimate {x : ℝ} (hx : 0 < x) (u r : ℝ) :
    2 * u * r - x * r ^ 2 ≤ u ^ 2 / x := by
  rw [le_div_iff₀ hx]
  linarith [sq_nonneg (u - r * x)]

public theorem solution {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    1 / (a + b + c + d) ≤ 1 / 64 * (1 / a + 1 / b + 4 / c + 16 / d) := by
  let r := 8 / (a + b + c + d)
  have id : (a + b + c + d) * r ^ 2 = 8 * r := by
    rw [sq, ← mul_assoc, show (a + b + c + d) * r = 8 from
      mul_div_cancel₀ _ (by linarith)]
  have l₁ := estimate ha 1 r
  have l₂ := estimate hb 1 r
  have l₃ := estimate hc 2 r
  have l₄ := estimate hd 4 r
  norm_num only at l₁ l₂ l₃ l₄
  have h : 8 * r ≤ 1 / a + 1 / b + 4 / c + 16 / d := by linarith
  unfold r at h
  rw [div_eq_mul_inv (8 : ℝ)] at h
  rw [div_eq_mul_inv (1 : ℝ) (a + b + c + d)]
  linarith

end Bariz.Turkey.Akdeniz1999.P1_2_3
