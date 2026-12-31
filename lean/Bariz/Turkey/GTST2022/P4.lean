module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.NormNum

/-!
# Turkey EGMO Team Selection Test 2022, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2802961p24699177)

## Restatement

There are $100$ red buckets and $k$ white buckets, all initially empty.
In each move we choose a red bucket and a white bucket and pour the same
positive amount of water into each. After finitely many moves, every bucket
contains water, and any two buckets chosen together at least once contain
equal amounts. Find all possible values of $k$.

## Solution

**Answer.** $k=100$.

Write $a_{ij}$ for the total amount poured into each bucket when red
bucket $i$ and white bucket $j$ were chosen together. Let $r_i,c_j$ be
the final amounts in these two buckets. Then
$$
\frac{a_{ij}}{r_i}=\frac{a_{ij}}{c_j}
$$
since either $a_{ij}=0$ or $r_i=c_j$. Summing over all pairs gives
$$
100=\sum_i\frac{\sum_j a_{ij}}{r_i}
=\sum_j\frac{\sum_i a_{ij}}{c_j}=k.
$$
Conversely, pair the red and white buckets and pour one litre into each
pair, one pair at a time. $\square$
-/

namespace Bariz.Turkey.GTST2022.P4

open Finset

/-- Repeated moves with a pair can be combined into one move.
Conversely, make one move for each positive entry of the matrix. -/
@[expose] public def Possible (m n : ℕ) : Prop :=
  ∃ a : Fin m → Fin n → ℝ, (∀ i j, 0 ≤ a i j) ∧
    (∀ i, 0 < ∑ j, a i j) ∧ (∀ j, 0 < ∑ i, a i j) ∧
    ∀ i j, 0 < a i j → ∑ l, a i l = ∑ l, a l j

public theorem classification (m n : ℕ) : Possible m n ↔ m = n := by
  constructor
  · rintro ⟨a, pos, red, white, same⟩
    have pair (i : Fin m) (j : Fin n) :
        a i j / (∑ l, a i l) = a i j / (∑ l, a l j) := by
      rcases (pos i j).eq_or_lt with h | h
      · rw [← h, zero_div, zero_div]
      · rw [same i j h]
    suffices (m : ℝ) = n by exact_mod_cast this
    calc
      _ = ∑ i, ∑ j, a i j / (∑ l, a i l) := by
        simp_rw [← sum_div, fun i => div_self (red i).ne']
        simp
      _ = ∑ j, ∑ i, a i j / (∑ l, a l j) := by simp_rw [pair]; rw [sum_comm]
      _ = _ := by
        simp_rw [← sum_div, fun j => div_self (white j).ne']
        simp
  · rintro rfl
    refine ⟨fun i j => if i = j then 1 else 0, ?_, ?_, ?_, ?_⟩
    · intro i j
      by_cases h : i = j <;> simp [h]
    · simp
    · simp
    · simp

public theorem solution (k : ℕ) : Possible 100 k ↔ k = 100 :=
  (classification 100 k).trans eq_comm

end Bariz.Turkey.GTST2022.P4
