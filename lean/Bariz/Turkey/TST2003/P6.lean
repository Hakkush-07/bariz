module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat

/-!
# Turkey Team Selection Test 2003, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h528535p3007206)

## Restatement

Let $p(n)$ denote the number of nondecreasing sequences of positive integers
with sum $n$. Prove that for every positive integer $n$,
$$
\frac{1+p(1)+p(2)+\cdots+p(n-1)}{p(n)}\le\sqrt{2n}.
$$

## Solution

Put $p(0)=1$, counting the empty sequence. For each $k<n$, adding a part
$n-k$ to a partition of $k$ gives a partition of $n$ containing $n-k$.
Conversely, deleting one such part recovers the original partition.

Thus $\sum_{k=0}^{n-1}p(k)$ counts each partition of $n$ once for
every distinct part it contains. If a partition has $r$ distinct parts,
then
$$
n\ge1+2+\cdots+r=\frac{r(r+1)}2.
$$
Hence each partition is counted at most $\sqrt{2n}$ times, which proves
the claim. $\square$

## Formalization

A partition is a multiset of positive integers with the prescribed sum.
Reading the parts in nondecreasing order gives the sequence in the question.
-/

namespace Bariz.Turkey.TST2003.P6

open Finset

@[expose] public noncomputable def p (n : ℕ) := Fintype.card (Nat.Partition n)

private lemma distinct_sum (s : Finset ℕ) (hs : ∀ i ∈ s, 0 < i) :
    s.card * (s.card + 1) ≤ 2 * ∑ i ∈ s, i := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | ne
    · simp
    let k := s.max' ne
    have hk : k ∈ s := s.max'_mem _
    have bound : s.card ≤ k := by
      have sub : s ⊆ Icc 1 k := fun i hi => mem_Icc.mpr ⟨hs i hi, le_max' _ i hi⟩
      simpa [Nat.card_Icc] using card_le_card sub
    have prev := ih (s.erase k) (erase_ssubset hk) (fun i hi => hs i (mem_erase.mp hi).2)
    rw [← sum_erase_add _ _ hk, ← card_erase_add_one hk]
    rw [← card_erase_add_one hk] at bound
    nlinarith

private lemma distinct_bound {n : ℕ} (q : Nat.Partition n) :
    (q.parts.toFinset.card : ℝ) ≤ √(2 * n) := by
  have h := distinct_sum q.parts.toFinset (fun _ hi => q.parts_pos (Multiset.mem_toFinset.mp hi))
  have le : (∑ i ∈ q.parts.toFinset, i) ≤ n := by
    change q.parts.toFinset.sum id ≤ n
    rw [← sum_val]
    change q.parts.dedup.sum ≤ n
    have e := congrArg Multiset.sum (Multiset.sub_add_cancel (Multiset.dedup_le q.parts))
    rw [Multiset.sum_add, q.parts_sum] at e
    omega
  apply Real.le_sqrt_of_sq_le
  exact_mod_cast (show q.parts.toFinset.card ^ 2 ≤ 2 * n by nlinarith)

private lemma append_part {n k : ℕ} (h : k < n) :
    p k ≤ (univ.filter (fun q : Nat.Partition n => n - k ∈ q.parts)).card := by
  let addPart (q : Nat.Partition k) : Nat.Partition n := {
    parts := (n - k) ::ₘ q.parts
    parts_pos := by
      intro i hi
      rcases Multiset.mem_cons.mp hi with rfl | hi
      · omega
      · exact q.parts_pos hi
    parts_sum := by rw [Multiset.sum_cons, q.parts_sum]; omega }
  rw [p, ← card_univ]
  apply card_le_card_of_injOn addPart
  · intro q _
    exact mem_filter.mpr ⟨mem_univ _, Multiset.mem_cons_self _ _⟩
  · intro q _ r _ eq
    exact Nat.Partition.ext ((Multiset.cons_inj_right (n - k)).mp
      (congrArg Nat.Partition.parts eq))

private lemma count (n : ℕ) :
    (∑ k ∈ range n, p k) ≤ ∑ q : Nat.Partition n, q.parts.toFinset.card := by
  calc
    _ ≤ ∑ k ∈ range n, (univ.filter (fun q : Nat.Partition n => n - k ∈ q.parts)).card :=
      sum_le_sum (fun _ hk => append_part (mem_range.mp hk))
    _ = ∑ q : Nat.Partition n, ((range n).filter (fun k => n - k ∈ q.parts)).card := by
      simp only [card_filter]
      rw [sum_comm]
    _ ≤ _ := by
      refine sum_le_sum fun q _ => card_le_card_of_injOn (n - ·) ?_ ?_
      · intro k hk
        exact Multiset.mem_toFinset.mpr (mem_filter.mp hk).2
      · intro i hi j hj eq
        change n - i = n - j at eq
        have := mem_range.mp (mem_filter.mp hi).1
        have := mem_range.mp (mem_filter.mp hj).1
        omega

public theorem solution {n : ℕ} (hn : 0 < n) :
    ((1 + ∑ k ∈ Ico 1 n, p k : ℕ) : ℝ) / p n ≤ √(2 * n) := by
  have hp : 0 < p n := Fintype.card_pos
  have one : ∑ k ∈ range 1, p k = 1 := by simp [p]
  have combine := sum_range_add_sum_Ico p (show 1 ≤ n from hn)
  rw [one] at combine
  rw [combine, div_le_iff₀ (by positivity)]
  calc
    _ ≤ ((∑ q : Nat.Partition n, q.parts.toFinset.card : ℕ) : ℝ) := by exact_mod_cast count n
    _ = ∑ q : Nat.Partition n, (q.parts.toFinset.card : ℝ) := by push_cast; rfl
    _ ≤ ∑ _q : Nat.Partition n, √(2 * n) := sum_le_sum fun q _ => distinct_bound q
    _ = _ := by simp [p, mul_comm]

end Bariz.Turkey.TST2003.P6
