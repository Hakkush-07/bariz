module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Turkey Mathematical Olympiad 2010, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h382469p2119598)

## Restatement

Let $a_1,\ldots,a_n$ be positive reals with $a_1\cdots a_n=1$. Prove that
$$
\sum_{i=1}^n\frac{a_i}{\sqrt{a_i^4+3}}\le\frac12\sum_{i=1}^n\frac1{a_i}.
$$

## Solution

For $a>0$, write $t=1/\sqrt a$. Since
$a^4+3-(a+1)^2=(a-1)^2(a^2+2a+2)$, we have
$$
\frac{a}{\sqrt{a^4+3}}\le\frac a{a+1}=\frac1{1+t^2}.
$$
Now
$$
\frac1{2a}-\frac1{1+t^2}-\frac32(t-1)
=\frac{(t-1)^2(t^2-t+1)}{2(1+t^2)}\ge0.
$$
Summing gives the result since the numbers $1/\sqrt{a_i}$ have product
$1$ and hence arithmetic mean at least $1$. $\square$
-/

namespace Bariz.Turkey.MO2010.P3

private lemma bound {a : ℝ} (ha : 0 < a) :
    a / √(a ^ 4 + 3) + 3 / 2 * (√(a⁻¹) - 1) ≤ 1 / 2 * (1 / a) := by
  have sq : a + 1 ≤ √(a ^ 4 + 3) := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    linarith only [show 0 ≤ (a - 1) ^ 2 * (a ^ 2 + 2 * a + 2) by positivity]
  let t := √(a⁻¹)
  have ht : t ^ 2 = a⁻¹ := Real.sq_sqrt (by positivity)
  have h : 1 / (1 + t ^ 2) + 3 / 2 * (t - 1) ≤ t ^ 2 / 2 := by
    have hp : 0 ≤ t ^ 2 - t + 1 := by nlinarith [sq_nonneg (2 * t - 1)]
    field_simp
    linarith only [mul_nonneg (sq_nonneg (t - 1)) hp]
  have eq : 1 / (1 + t ^ 2) = a / (a + 1) := by rw [ht]; field_simp
  rw [eq, ht] at h
  rw [one_div a, one_div, inv_mul_eq_div]
  exact le_trans (add_le_add_left (div_le_div_of_nonneg_left ha.le (by positivity) sq) _) h

public theorem solution {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 < a i) (p : ∏ i, a i = 1) :
    ∑ i, a i / √(a i ^ 4 + 3) ≤ 1 / 2 * ∑ i, 1 / a i := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => bound (ha i))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h
  have am := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (inv_pos.mpr (ha i))))
  rw [← Real.log_prod (fun i _ => (Real.sqrt_pos.mpr (inv_pos.mpr (ha i))).ne'),
    ← Real.sqrt_prod _ (fun i _ => (inv_pos.mpr (ha i)).le), Finset.prod_inv_distrib, p,
    inv_one, Real.sqrt_one, Real.log_one] at am
  exact le_trans (le_add_of_nonneg_right (mul_nonneg (by norm_num) am)) h

end Bariz.Turkey.MO2010.P3
