module

public import Mathlib.NumberTheory.ZetaValues
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Turkey Mathematical Olympiad 1994, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h112308p638049)

## Restatement

For each positive integer $n$, let $a_n$ be the nearest integer to
$\sqrt n$. Evaluate
$$
\sum_{n=1}^\infty\frac1{a_n^3}.
$$

## Solution

The nearest integer is $k$ exactly when
$$
k^2-k+\frac14<n<k^2+k+\frac14.
$$
Neither endpoint is an integer. Thus $n$ runs from $k^2-k+1$ to
$k^2+k$ inclusive, giving $2k$ terms. Grouping consecutive terms and
using the Basel sum gives
$$
\sum_{n=1}^\infty\frac1{a_n^3}
=\sum_{k=1}^\infty\frac{2k}{k^3}
=2\cdot\frac{\pi^2}{6}=\frac{\pi^2}{3}.
$$
$\square$
-/

namespace Bariz.Turkey.MO1994.P1

open Finset Filter Real
open scoped Topology

public noncomputable def nearest (n : ℕ) : ℕ := ⌊√(n : ℝ) + 1 / 2⌋₊

private lemma block {k i : ℕ} (hi : i < 2 * (k + 1)) :
    nearest (k * (k + 1) + i + 1) = k + 1 := by
  have bound : (i : ℝ) + 1 ≤ 2 * (k + 1 : ℝ) := by exact_mod_cast hi
  apply (Nat.floor_eq_iff (by positivity)).mpr
  push_cast
  constructor
  · rw [← sub_le_iff_le_add]
    apply le_sqrt_of_sq_le
    linarith [Nat.cast_nonneg (α := ℝ) i]
  · rw [← lt_sub_iff_add_lt]
    apply (sqrt_lt' (by linarith [Nat.cast_nonneg (α := ℝ) k])).mpr
    linarith

private lemma partial_sum (k : ℕ) :
    ∑ n ∈ range (k * (k + 1)), 1 / (nearest (n + 1) : ℝ) ^ 3 =
      2 * ∑ i ∈ range (k + 1), 1 / (i : ℝ) ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) by ring,
      sum_range_add, ih, sum_range_succ (fun i => 1 / (i : ℝ) ^ 2) (k + 1), mul_add (2 : ℝ)]
    congr 1
    calc
      _ = ∑ _i ∈ range (2 * (k + 1)), 1 / (↑(k + 1 : ℕ) : ℝ) ^ 3 :=
        sum_congr rfl fun i hi => by rw [block (mem_range.mp hi)]
      _ = _ := by
        rw [sum_const, card_range, nsmul_eq_mul]
        push_cast
        field_simp

public theorem solution :
    HasSum (fun n : ℕ => 1 / (nearest (n + 1) : ℝ) ^ 3) (π ^ 2 / 3) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun _ => by positivity) _).mpr
  have inc : StrictMono (fun k : ℕ => k * (k + 1)) :=
    strictMono_nat_of_lt_succ fun k => by nlinarith
  refine (tendsto_iff_tendsto_subseq_of_monotone ?_ inc.tendsto_atTop).mpr ?_
  · apply monotone_nat_of_le_succ
    intro k
    rw [sum_range_succ]
    exact le_add_of_nonneg_right (by positivity)
  · have h := (hasSum_zeta_two.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).const_mul 2
    rw [show 2 * (π ^ 2 / 6) = π ^ 2 / 3 by ring] at h
    exact h.congr fun k => (partial_sum k).symm

end Bariz.Turkey.MO1994.P1
