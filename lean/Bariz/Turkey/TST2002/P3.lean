module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Turkey Team Selection Test 2002, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h528436p3006281)

## Restatement

Let $n$ be a positive integer and $a_1,\ldots,a_n$ be real numbers.
Prove that there are integers $1\le m,k\le n$ such that
$$
\left|\sum_{i=1}^m a_i-\sum_{i=m+1}^n a_i\right|\le|a_k|.
$$

## Solution

Write $S_m$ for the difference inside the absolute value, allowing
$m=0$ as well. Then $S_0=-S_n$ and $S_k-S_{k-1}=2a_k$.

There are two consecutive terms $S_{k-1},S_k$ with zero between
them, possibly at one endpoint. Then
$$
|S_{k-1}|+|S_k|=|S_k-S_{k-1}|=2|a_k|,
$$
so at least one of the two absolute values is at most $|a_k|$. If
we chose $m=0$, we may take $m=n$ instead. $\square$
-/

namespace Bariz.Turkey.TST2002.P3

open Finset

private lemma crossing (s : ℕ → ℝ) {n : ℕ} (hn : 0 < n) (h : s 0 = -s n) :
    ∃ k < n, (s k ≤ 0 ∧ 0 ≤ s (k + 1)) ∨ (0 ≤ s k ∧ s (k + 1) ≤ 0) := by
  by_contra! bad
  have pos (i) (hi : i ≤ n) : 0 ≤ s 0 → 0 ≤ s i := by
    induction i with
    | zero => exact id
    | succ i ih =>
      intro h0
      exact (bad i hi).2 (ih (by omega) h0) |>.le
  have neg (i) (hi : i ≤ n) : s 0 ≤ 0 → s i ≤ 0 := by
    induction i with
    | zero => exact id
    | succ i ih =>
      intro h0
      exact (bad i hi).1 (ih (by omega) h0) |>.le
  rcases le_total (s 0) 0 with left | right
  · have := neg n le_rfl left
    have := (bad 0 hn).1 left
    have := (bad 0 hn).2 (by linarith)
    linarith
  · have := pos n le_rfl right
    have := (bad 0 hn).2 right
    have := (bad 0 hn).1 (by linarith)
    linarith

public theorem solution {n : ℕ} (hn : 0 < n) (a : ℕ → ℝ) :
    ∃ m, 0 < m ∧ m ≤ n ∧ ∃ k < n,
      |(∑ i ∈ range m, a i) - ∑ i ∈ Ico m n, a i| ≤ |a k| := by
  let s (i) := 2 * (∑ j ∈ range i, a j) - ∑ j ∈ range n, a j
  have h : s 0 = -s n := by simp [s]; ring
  have eq (i) (hi : i ≤ n) :
      (∑ j ∈ range i, a j) - (∑ j ∈ Ico i n, a j) = s i := by
    unfold s
    linarith only [sum_range_add_sum_Ico a hi]
  obtain ⟨k, hk, hcross⟩ := crossing s hn h
  have step : s (k + 1) = s k + 2 * a k := by unfold s; rw [sum_range_succ]; ring
  have bound : |s k| ≤ |a k| ∨ |s (k + 1)| ≤ |a k| := by
    rcases hcross with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [abs_of_nonpos h₁, abs_of_nonneg h₂]
      by_cases he : -s k ≤ |a k|
      · exact Or.inl he
      · exact Or.inr (by linarith [le_abs_self (a k)])
    · rw [abs_of_nonneg h₁, abs_of_nonpos h₂]
      by_cases he : s k ≤ |a k|
      · exact Or.inl he
      · exact Or.inr (by linarith [neg_le_abs (a k)])
  rcases bound with left | right
  · by_cases zero : k = 0
    · subst k
      rw [h, abs_neg] at left
      exact ⟨n, hn, le_rfl, 0, hn, by rwa [eq n le_rfl]⟩
    · exact ⟨k, Nat.pos_of_ne_zero zero, hk.le, k, hk, by rwa [eq k hk.le]⟩
  · exact ⟨k + 1, by omega, hk, k, hk, by rwa [eq _ hk]⟩

end Bariz.Turkey.TST2002.P3
