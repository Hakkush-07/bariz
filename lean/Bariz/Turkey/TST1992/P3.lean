module

public import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Turkey Team Selection Test 1992, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h396508p2204943)

## Restatement

Let $x_1,\ldots,x_{n+1}$ be positive real numbers such that
$$
\frac1{1+x_1}+\cdots+\frac1{1+x_{n+1}}=1.
$$
Prove that $x_1\cdots x_{n+1}\ge n^{n+1}$.

## Solution

Write $y_i=1/(1+x_i)$. Then $x_i y_i=1-y_i=\sum_{j\ne i}y_j$.
By the arithmetic and geometric mean inequality,
$$
x_i y_i\ge n\left(\prod_{j\ne i} y_j\right)^{1/n}.
$$
Multiply these $n+1$ inequalities. Each $y_j$ occurs under a root
exactly $n$ times, so the right side is $n^{n+1}\prod_j y_j$.
Cancelling the positive product gives the result. $\square$
-/

namespace Bariz.Turkey.TST1992.P3

open Finset

public theorem solution {n : ℕ} (hn : 0 < n) (x : Fin (n + 1) → ℝ)
    (pos : ∀ i, 0 < x i) (sum : ∑ i, 1 / (1 + x i) = 1) :
    (n : ℝ) ^ (n + 1) ≤ ∏ i, x i := by
  let y (i) := 1 / (1 + x i)
  let z (i) := y i ^ (n : ℝ)⁻¹
  have yp (i) : 0 < y i := by unfold y; have := pos i; positivity
  have zp (i) : 0 < z i := Real.rpow_pos_of_pos (yp i) _
  have np : 0 < (n : ℝ) := by positivity
  have row (i) : (n : ℝ) * ∏ j, z j ≤ x i * y i * z i := by
    have total : ∑ j ∈ univ.erase i, y j = x i * y i := by
      have h := add_sum_erase univ y (mem_univ i)
      rw [show ∑ j, y j = 1 from sum] at h
      have e : y i * (1 + x i) = 1 := div_mul_cancel₀ _ (by have := pos i; positivity)
      linarith
    have am := Real.geom_mean_le_arith_mean_weighted (univ.erase i)
      (fun _ => (n : ℝ)⁻¹) y (fun _ _ => by positivity) (by
        rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
          Nat.add_sub_cancel, nsmul_eq_mul, mul_inv_cancel₀ np.ne']) (fun j _ => (yp j).le)
    rw [← mul_sum, total, le_inv_mul_iff₀ np] at am
    rw [← prod_erase_mul univ z (mem_univ i), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right am (zp i).le
  have cancel : ∏ i, y i = (∏ i, z i) ^ n := by
    rw [← prod_pow]
    exact prod_congr rfl fun i _ => (Real.rpow_inv_natCast_pow (yp i).le hn.ne').symm
  have p : 0 < ∏ i, z i := prod_pos fun i _ => zp i
  have all := prod_le_prod₀ (s := univ)
    (fun _ _ => (mul_pos np p).le) (fun i _ => row i)
  rw [prod_const, card_univ, Fintype.card_fin, mul_pow, prod_mul_distrib,
    prod_mul_distrib, cancel, mul_assoc, ← pow_succ] at all
  exact le_of_mul_le_mul_right all (pow_pos p _)

end Bariz.Turkey.TST1992.P3
