module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Bounds.Defs
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 1997, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h448863p2526271)

## Restatement

Let $n\ge2$ and let $x_1,\ldots,x_n$ be positive real numbers satisfying
$\sum_{i=1}^n x_i^2=1$. Find the minimum of
$$\sum_{i=1}^n\frac{x_i^5}{x_1+\cdots+x_n-x_i}.$$

## Solution

Write $s=\sum x_i$ and let $A$ be the given sum. By Cauchy–Schwarz,
$$
1=\left(\sum x_i^2\right)^2\le s\sum x_i^3,\qquad
\left(\sum x_i^3\right)^2\le A\sum x_i(s-x_i)=A(s^2-1).
$$
Another application gives $s^2\le n\sum x_i^2=n$. Thus
$1\le A s^2(s^2-1)\le A n(n-1)$.
Taking all $x_i=1/\sqrt n$ gives equality throughout. The minimum is
therefore $1/(n(n-1))$. $\square$
-/

namespace Bariz.Turkey.TST1997.P6

open Finset

private lemma lower {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ)
    (hx : ∀ i, 0 < x i) (h : ∑ i, x i ^ 2 = 1) :
    1 / ((n : ℝ) * (n - 1)) ≤ ∑ i, x i ^ 5 / ((∑ j, x j) - x i) := by
  let s := ∑ i, x i
  let F (i) := x i ^ 5 / (s - x i)
  have hd (i : Fin n) : 0 < s - x i := by
    obtain ⟨j, hj, ne⟩ := exists_mem_ne
      (show 1 < #(univ : Finset (Fin n)) by rw [card_univ, Fintype.card_fin]; exact hn) i
    unfold s
    rw [← sum_erase_add _ x (mem_univ i), add_sub_cancel_right]
    exact sum_pos (fun k _ => hx k) ⟨j, mem_erase.mpr ⟨ne, hj⟩⟩
  have hp (i) : 0 ≤ F i := div_nonneg (pow_nonneg (hx i).le _) (hd i).le
  have cs : 1 ≤ s * ∑ i, x i ^ 3 := by
    have e := sum_sq_le_sum_mul_sum_of_sq_le_mul univ (r := fun i => x i ^ 2)
      (f := x) (g := fun i => x i ^ 3) (fun i _ => (hx i).le)
      (fun i _ => pow_nonneg (hx i).le _) (fun i _ => by apply le_of_eq; ring)
    rwa [h, one_pow] at e
  have ct : (∑ i, x i ^ 3) ^ 2 ≤ (∑ i, F i) * (s ^ 2 - 1) := by
    have e := sum_sq_le_sum_mul_sum_of_sq_le_mul univ (r := fun i => x i ^ 3)
      (f := F) (g := fun i => x i * (s - x i)) (fun i _ => hp i)
      (fun i _ => mul_nonneg (hx i).le (hd i).le) (fun i _ => by
        apply le_of_eq
        unfold F
        rw [← mul_assoc, mul_right_comm, div_mul_cancel₀ _ (hd i).ne']
        ring)
    have sum : ∑ i, x i * (s - x i) = s ^ 2 - 1 := by
      simp_rw [mul_sub, ← sq, sum_sub_distrib, ← sum_mul, h]
      exact congrArg (· - 1) (sq s).symm
    rwa [sum] at e
  have hs : s ^ 2 ≤ n := by
    have e := sq_sum_le_card_mul_sum_sq (s := univ) (f := x)
    simpa only [h, card_univ, Fintype.card_fin, mul_one] using e
  have pos : 1 < (n : ℝ) := by exact_mod_cast hn
  apply (div_le_iff₀ (mul_pos (by linarith) (sub_pos.mpr pos))).mpr
  calc
    1 ≤ (s * ∑ i, x i ^ 3) ^ 2 := one_le_pow₀ cs
    _ ≤ s ^ 2 * ((∑ i, F i) * (s ^ 2 - 1)) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left ct (sq_nonneg _)
    _ = (∑ i, F i) * (s ^ 2 * (s ^ 2 - 1)) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (sum_nonneg (fun i _ => hp i))
      exact (mul_le_mul_of_nonneg_left (sub_le_sub hs le_rfl) (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_right hs (by linarith))

public theorem solution {n : ℕ} (hn : 2 ≤ n) :
    IsLeast {a : ℝ | ∃ x : Fin n → ℝ, (∀ i, 0 < x i) ∧ ∑ i, x i ^ 2 = 1 ∧
      ∑ i, x i ^ 5 / ((∑ j, x j) - x i) = a} (1 / ((n : ℝ) * (n - 1))) := by
  constructor
  · have pos : 1 < (n : ℝ) := by exact_mod_cast hn
    have np : 0 < (n : ℝ) := by linarith
    let t := √(1 / (n : ℝ))
    have ht : 0 < t := by unfold t; positivity
    have eq : n * t ^ 2 = 1 := by
      unfold t
      rw [Real.sq_sqrt (by positivity), mul_one_div, div_self np.ne']
    refine ⟨fun _ => t, fun _ => ht, ?_, ?_⟩
    · simpa using eq
    · simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [show n * t - t = (n - 1 : ℝ) * t by ring]
      have hne := (sub_pos.mpr pos).ne'
      field_simp
      nlinarith only [congrArg (· ^ 2) eq]
  · rintro a ⟨x, hx, h, rfl⟩
    exact lower hn x hx h

end Bariz.Turkey.TST1997.P6
