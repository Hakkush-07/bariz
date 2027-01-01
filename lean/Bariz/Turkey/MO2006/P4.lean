module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp

/-!
# Turkey Mathematical Olympiad 2006, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h127273p722414)

## Restatement

Let $n\ge2$ and let $x_1,\ldots,x_n$ be positive real numbers with
$$
\sum_{i=1}^n x_i=\sum_{i=1}^n x_i^2=t.
$$
Prove that
$$
\sum_{i\ne j}\frac{x_i}{x_j}\ge\frac{(n-1)^2t}{t-1}.
$$

## Solution

Sum over all ordered pairs $i\ne j$. We have
$\sum_{i\ne j}x_ix_j=t^2-t>0$. Hence by Cauchy–Schwarz,
$$
\sum_{i\ne j}\frac{x_i}{x_j}
=\sum_{i\ne j}\frac{x_i^2}{x_ix_j}
\ge\frac{\big(\sum_{i\ne j}x_i\big)^2}{\sum_{i\ne j}x_ix_j}
=\frac{(n-1)^2t^2}{t^2-t}=\frac{(n-1)^2t}{t-1}.
$$
$\square$
-/

namespace Bariz.Turkey.MO2006.P4

open Finset

private lemma tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (r : ℝ) :
    2 * r * x - r ^ 2 * x * y ≤ x / y := by
  rw [le_div_iff₀ hy]
  linarith only [mul_nonneg hx.le (sq_nonneg (1 - r * y))]

public theorem solution {n : ℕ} (hn : 2 ≤ n) {x : Fin n → ℝ} (hx : ∀ i, 0 < x i)
    {t : ℝ} (sum : ∑ i, x i = t) (sqsum : ∑ i, x i ^ 2 = t) :
    ((n : ℝ) - 1) ^ 2 * t / (t - 1) ≤ ∑ i, ∑ j ∈ univ.erase i, x i / x j := by
  have rem (i : Fin n) : ∑ j ∈ univ.erase i, x j = t - x i := by
    rw [← sum, sum_erase_eq_sub (mem_univ i)]
  have rest (i : Fin n) : x i < t := by
    have h : 0 < (univ.erase i).card := by simp; omega
    have h' := sum_pos (s := univ.erase i) (fun j _ => hx j) (card_pos.mp h)
    rw [rem] at h'
    linarith
  have one : 1 < t := by
    by_contra! h
    have lt := sum_lt_sum_of_nonempty
      (s := univ) (f := fun i => x i ^ 2) (g := x)
      (show (univ : Finset (Fin n)).Nonempty from ⟨⟨0, by omega⟩, mem_univ _⟩)
      (fun i _ => by nlinarith [rest i, hx i])
    linarith
  let r := ((n : ℝ) - 1) / (t - 1)
  have row (i : Fin n) :
      (2 * r * (n - 1 : ℝ) - r ^ 2 * t) * x i + r ^ 2 * x i ^ 2 ≤
        ∑ j ∈ univ.erase i, x i / x j := by
    have h := sum_le_sum (s := univ.erase i) (fun j _ => tangent (hx i) (hx j) r)
    rw [sum_sub_distrib, sum_const, ← mul_sum, rem, card_erase_of_mem (mem_univ i),
      card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one] at h
    linarith only [h]
  have h := sum_le_sum (s := univ) (fun i _ => row i)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum, sqsum] at h
  refine le_trans (le_of_eq ?_) h
  unfold r
  field_simp
  ring

end Bariz.Turkey.MO2006.P4
