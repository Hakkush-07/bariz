module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Turkey EGMO Team Selection Test 2025, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3496644p33954167)

## Restatement

Does there exist a sequence of positive real numbers $a_1,a_2,\ldots$ such that
$$
\sum_{i=1}^n a_i \ge n^2
\qquad\text{and}\qquad
\sum_{i=1}^n a_i^2 \le n^3+2025n
$$
for every positive integer $n$?

## Solution

**Answer.** No.

Replace $2025$ by any fixed real number $C$ and allow arbitrary real terms.
The lower bound says that the average of the first $n$ terms is at least $n$.
Measure how far these terms are from $n$ by expanding
$$
\begin{aligned}
\sum_{i=1}^n (a_i-n)^2
&= \sum_{i=1}^n a_i^2 - 2n\sum_{i=1}^n a_i + n^3 \\
&\le (n^3+Cn)-2n^3+n^3 = Cn.
\end{aligned}
$$

Each square is nonnegative. Keeping just the first one gives
$$
n^2-2a_1n \le (a_1-n)^2 \le Cn.
$$
Dividing by $n$ yields $n\le C+2a_1$. The right side is fixed, so choosing
a larger positive integer $n$ gives a contradiction. $\square$
-/

namespace Bariz.Turkey.GTST2025.P2

open Finset

variable {a : ℕ → ℝ} {n : ℕ} {C : ℝ}

/-- The cubic terms cancel when we apply both bounds to the expanded sum. -/
lemma deviation_bound (lower : (n : ℝ) ^ 2 ≤ ∑ i ∈ Icc 1 n, a i)
    (upper : ∑ i ∈ Icc 1 n, a i ^ 2 ≤ (n : ℝ) ^ 3 + C * n) :
    ∑ i ∈ Icc 1 n, (a i - n) ^ 2 ≤ C * n := by
  calc
    _ = (∑ i ∈ Icc 1 n, a i ^ 2) - 2 * (∑ i ∈ Icc 1 n, a i) * n + (n : ℝ) ^ 3 := by
      simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
        sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      ring
    _ ≤ C * n := by
      linarith only [upper, mul_le_mul_of_nonneg_right lower (Nat.cast_nonneg n)]

/-- The first square alone bounds the length of any admissible prefix. -/
lemma length_bound (hn : 0 < n) (dev : ∑ i ∈ Icc 1 n, (a i - n) ^ 2 ≤ C * n) :
    (n : ℝ) ≤ C + 2 * a 1 := by
  have first : (a 1 - n) ^ 2 ≤ C * n :=
    (single_le_sum (f := fun i => (a i - n) ^ 2) (fun i _ => sq_nonneg _)
      (mem_Icc.mpr ⟨le_rfl, hn⟩)).trans dev
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hn : (0 : ℝ) < n)
  linarith only [first, sq_nonneg (a 1)]

/-- No real sequence satisfies both estimates for any fixed real constant $C$. -/
public theorem no_sequence (C : ℝ) :
    ¬ ∃ a : ℕ → ℝ, ∀ n : ℕ, 0 < n →
      (n : ℝ) ^ 2 ≤ ∑ i ∈ Icc 1 n, a i ∧
      ∑ i ∈ Icc 1 n, a i ^ 2 ≤ (n : ℝ) ^ 3 + C * n := by
  rintro ⟨a, bounds⟩
  obtain ⟨n, large⟩ := exists_nat_gt (max 0 (C + 2 * a 1))
  obtain ⟨pos, gt⟩ := max_lt_iff.mp large
  have hn := Nat.cast_pos.mp pos
  obtain ⟨lower, upper⟩ := bounds n hn
  exact gt.not_ge (length_bound hn (deviation_bound lower upper))

public theorem solution :
    ¬ ∃ a : ℕ → ℝ, (∀ i, 0 < i → 0 < a i) ∧
      ∀ n : ℕ, 0 < n →
        (n : ℝ) ^ 2 ≤ ∑ i ∈ Icc 1 n, a i ∧
        ∑ i ∈ Icc 1 n, a i ^ 2 ≤ (n : ℝ) ^ 3 + 2025 * n := by
  rintro ⟨a, _, bounds⟩
  exact no_sequence 2025 ⟨a, bounds⟩

end Bariz.Turkey.GTST2025.P2
