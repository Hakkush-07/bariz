module

public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Turkey Team Selection Test 1989, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h553578p3216014)

## Restatement

There are $n\ge2$ weights, each weighing a positive integer less
than $n$. Their total weight is less than $2n$. Prove that some
subset has total weight exactly $n$.

## Solution

Line up the weights in any order and write down the $n+1$ running
totals, starting with $0$. Two of them have the same remainder
modulo $n$. Their difference is the sum of the weights between
them, so it is positive and less than $2n$. The only possible
multiple of $n$ is $n$ itself. This argument also works without
the upper bound on each weight. $\square$
-/

namespace Bariz.Turkey.TST1989.P5

open Finset

/-- The two equal remainders even give a consecutive block. -/
private lemma block {n : ℕ} (hn : 0 < n) (w : Fin n → ℕ) (pos : ∀ i, 0 < w i)
    (total : ∑ i, w i < 2 * n) : ∃ s : Finset (Fin n), ∑ i ∈ s, w i = n := by
  let first := fun j : Fin (n + 1) => univ.filter (fun i : Fin n => i.val < j.val)
  let sumTo := fun j => ∑ i ∈ first j, w i
  let r : Fin (n + 1) → Fin n := fun j => ⟨sumTo j % n, Nat.mod_lt _ hn⟩
  obtain ⟨i, j, ij, eq⟩ := Fintype.exists_ne_map_eq_of_card_lt r (by simp)
  wlog lt : i < j generalizing i j
  · exact this j i ij.symm eq.symm (lt_of_le_of_ne (not_lt.mp lt) ij.symm)
  have sub : first i ⊆ first j := fun k hk =>
    mem_filter.mpr ⟨mem_univ _, lt_trans (mem_filter.mp hk).2 lt⟩
  let s := first j \ first i
  have nonempty : s.Nonempty := by
    refine ⟨⟨i.val, by omega⟩, ?_⟩
    simp [s, first, Fin.lt_def.mp lt]
  have small : ∑ k ∈ s, w k < 2 * n :=
    lt_of_le_of_lt (sum_le_sum_of_subset (subset_univ s)) total
  have positive := sum_pos (fun k _ => pos k) nonempty
  have difference : ∑ k ∈ s, w k = sumTo j - sumTo i :=
    Nat.eq_sub_of_add_eq (sum_sdiff sub)
  have same : sumTo i ≡ sumTo j [MOD n] := congrArg Fin.val eq
  have dvd : n ∣ ∑ k ∈ s, w k := by
    rw [difference]
    exact (Nat.modEq_iff_dvd' (sum_le_sum_of_subset sub)).mp same
  obtain ⟨m, hm⟩ := dvd
  refine ⟨s, ?_⟩
  have low : 0 < m := Nat.pos_of_mul_pos_left (hm ▸ positive : 0 < n * m)
  have high : m < 2 := by
    apply Nat.lt_of_mul_lt_mul_left (a := n)
    rw [← hm, Nat.mul_comm n 2]
    exact small
  rw [hm, show m = 1 by omega, mul_one]

public theorem solution {n : ℕ} (hn : 2 ≤ n) (w : Fin n → ℕ)
    (weights : ∀ i, 0 < w i ∧ w i < n) (total : ∑ i, w i < 2 * n) :
    ∃ s : Finset (Fin n), ∑ i ∈ s, w i = n :=
  block (by omega) w (fun i => (weights i).1) total

end Bariz.Turkey.TST1989.P5
