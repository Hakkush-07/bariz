module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2021, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2570819p22067872)

## Restatement

For which positive integers $n$ are there real numbers $x_1,\ldots,x_n$
with $i\le x_i\le 2i$ for $1\le i\le n$ such that
$$
\frac{x_1^2+x_2^2+\cdots+x_n^2}{(x_1+2x_2+\cdots+nx_n)^2}
=\frac{27}{4n(n+1)(2n+1)}\,?
$$

## Solution

**Answer.** $n\equiv0,4,8\pmod9$.

Put $A=\sum x_i^2$, $B=\sum i^2=n(n+1)(2n+1)/6$ and $C=\sum ix_i$.
The equation is equivalent to $9C^2=8AB$. On the other hand,
$$
9C^2-8AB=(3C-4B)^2+8B\sum_{i=1}^n(x_i-i)(2i-x_i).
$$
Every term on the right is nonnegative. Thus we need exactly
$3C=4B$ and $x_i\in\{i,2i\}$ for each $i$.

Let $S$ be the set of indices for which $x_i=2i$. Then
$C=B+\sum_{i\in S}i^2$, so it remains to find $S$ with
$$
18\sum_{i\in S}i^2=n(n+1)(2n+1).
$$
Since at most one of the three factors on the right is divisible by $3$,
one of them must be divisible by $9$. This gives the stated residues.

For $n=0,4,8,9,13,17$ we may take, respectively,
$$
\varnothing,\quad\{1,3\},\quad\{2,8\},\quad\{1,2,3,9\},
\quad\{2,10,13\},\quad\{1,7,16,17\}.
$$
To pass from $n$ to $n+18$, add $n+1,n+4,n+11,n+12,n+14,n+15$ to $S$.
Indeed the sum of these six squares is $6n^2+114n+703$, exactly one third
of the sum of the next eighteen squares. This completes the induction.
$\square$
-/

namespace Bariz.Turkey.TST2021.P6

open Finset

private def total (n : ℕ) := n * (n + 1) * (2 * n + 1)

private lemma sum_sq (n : ℕ) : 6 * ∑ i ∈ Icc 1 n, i ^ 2 = total n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have step : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
      ext i
      simp only [mem_Icc, mem_insert]
      omega
    rw [step, sum_insert (by simp), mul_add, ih]
    unfold total
    ring

private def Selected (n : ℕ) : Prop :=
  ∃ S : Finset ℕ, S ⊆ Icc 1 n ∧ 18 * ∑ i ∈ S, i ^ 2 = total n

private def block (n : ℕ) : Finset ℕ :=
  {n + 1, n + 4, n + 11, n + 12, n + 14, n + 15}

private lemma next_block {n : ℕ} (h : Selected n) : Selected (n + 18) := by
  obtain ⟨S, sub, eq⟩ := h
  have rangeB : block n ⊆ Icc (n + 1) (n + 18) := by
    intro i hi
    simp only [block, mem_insert, mem_singleton] at hi
    rw [mem_Icc]
    omega
  have dis : Disjoint S (block n) := by
    refine disjoint_left.mpr ?_
    intro i hi hit
    have := (mem_Icc.mp (sub hi)).2
    have := (mem_Icc.mp (rangeB hit)).1
    omega
  refine ⟨S ∪ block n, union_subset ?_ ?_, ?_⟩
  · exact sub.trans (Icc_subset_Icc_right (by omega))
  · exact rangeB.trans (Icc_subset_Icc_left (by omega))
  rw [sum_union dis, mul_add, eq]
  have sumB : ∑ i ∈ block n, i ^ 2 = 6 * n ^ 2 + 114 * n + 703 := by
    simp [block, sum_insert]
    ring
  rw [sumB]
  unfold total
  ring

private lemma construct (n : ℕ) (good : n % 9 = 0 ∨ n % 9 = 4 ∨ n % 9 = 8) :
    Selected n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases large : 18 ≤ n
    · have step := next_block (ih (n - 18) (by omega) (by omega))
      rwa [Nat.sub_add_cancel large] at step
    have cases : n = 0 ∨ n = 4 ∨ n = 8 ∨ n = 9 ∨ n = 13 ∨ n = 17 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨∅, by decide⟩
    · exact ⟨{1, 3}, by decide⟩
    · exact ⟨{2, 8}, by decide⟩
    · exact ⟨{1, 2, 3, 9}, by decide⟩
    · exact ⟨{2, 10, 13}, by decide⟩
    · exact ⟨{1, 7, 16, 17}, by decide⟩

private lemma residues {n : ℕ} (h : Selected n) : n % 9 = 0 ∨ n % 9 = 4 ∨ n % 9 = 8 := by
  obtain ⟨S, _, eq⟩ := h
  have div : total n % 9 = 0 := by omega
  have e : n % 9 ≡ n [MOD 9] := Nat.mod_modEq _ _
  have r : total (n % 9) ≡ total n [MOD 9] :=
    (e.mul (e.add_right 1)).mul ((e.mul_left 2).add_right 1)
  have zero := (show total (n % 9) % 9 = total n % 9 from r).trans div
  have lt : n % 9 < 9 := Nat.mod_lt _ (by decide)
  generalize n % 9 = a at *
  interval_cases a <;> first | decide | contradiction

@[expose] public def Valid (n : ℕ) (x : ℕ → ℝ) : Prop :=
  (∀ i ∈ Icc 1 n, (i : ℝ) ≤ x i ∧ x i ≤ 2 * i) ∧
    (∑ i ∈ Icc 1 n, x i ^ 2) / (∑ i ∈ Icc 1 n, (i : ℝ) * x i) ^ 2 =
      27 / (4 * (n : ℝ) * (n + 1) * (2 * n + 1))

private noncomputable def squares (S : Finset ℕ) := ∑ i ∈ S, (i : ℝ) ^ 2

private lemma squares_cast (S : Finset ℕ) :
    squares S = ((∑ i ∈ S, i ^ 2 : ℕ) : ℝ) := by simp [squares]

private lemma valid_iff {n : ℕ} (hn : 0 < n) {x : ℕ → ℝ}
    (bounds : ∀ i ∈ Icc 1 n, (i : ℝ) ≤ x i ∧ x i ≤ 2 * i) :
    Valid n x ↔
      (∀ i ∈ Icc 1 n, x i = i ∨ x i = 2 * i) ∧
      3 * ∑ i ∈ Icc 1 n, (i : ℝ) * x i = 4 * squares (Icc 1 n) := by
  let I := Icc 1 n
  let A := ∑ i ∈ I, x i ^ 2
  let B := squares I
  let C := ∑ i ∈ I, (i : ℝ) * x i
  let gap (i : ℕ) := (x i - i) * (2 * i - x i)
  have gap_nonneg : ∀ i ∈ I, 0 ≤ gap i := by
    intro i hi
    exact mul_nonneg (sub_nonneg.mpr (bounds i hi).1) (sub_nonneg.mpr (bounds i hi).2)
  have formula : 6 * B = (n : ℝ) * (n + 1) * (2 * n + 1) := by
    unfold B I
    rw [squares_cast]
    exact_mod_cast sum_sq n
  have posB : 0 < B := by
    have : 0 < (n : ℝ) * (n + 1) * (2 * n + 1) := by positivity
    linarith
  have posC : 0 < C := by
    apply Finset.sum_pos _ (show I.Nonempty from ⟨1, mem_Icc.mpr ⟨le_rfl, hn⟩⟩)
    intro i hi
    have hi' : (0 : ℝ) < i := by exact_mod_cast (mem_Icc.mp hi).1
    exact mul_pos hi' (hi'.trans_le (bounds i hi).1)
  have gaps : ∑ i ∈ I, gap i = 3 * C - A - 2 * B := by
    unfold C A B squares
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    unfold gap
    ring
  have id : 9 * C ^ 2 - 8 * A * B = (3 * C - 4 * B) ^ 2 + 8 * B * ∑ i ∈ I, gap i := by
    rw [gaps]
    ring
  have denom : 4 * (n : ℝ) * (n + 1) * (2 * n + 1) = 24 * B := by linarith
  rw [Valid, and_iff_right bounds, denom, div_eq_div_iff (pow_ne_zero 2 posC.ne')
    (mul_ne_zero (by norm_num) posB.ne')]
  change A * (24 * B) = 27 * C ^ 2 ↔ _ ∧ 3 * C = 4 * B
  have scale : 0 < 8 * B := by positivity
  rw [show A * (24 * B) = 27 * C ^ 2 ↔ 9 * C ^ 2 - 8 * A * B = 0 by
    constructor <;> intro h <;> linarith,
    id, add_eq_zero_iff_of_nonneg (sq_nonneg _) (mul_nonneg scale.le (sum_nonneg gap_nonneg)),
    sq_eq_zero_iff, sub_eq_zero, mul_eq_zero_iff_left scale.ne',
    sum_eq_zero_iff_of_nonneg gap_nonneg, and_comm]
  simp only [gap, mul_eq_zero, sub_eq_zero, I]
  simp_rw [eq_comm (a := (2 : ℝ) * _)]

private lemma doubled {n : ℕ} {S : Finset ℕ} (sub : S ⊆ Icc 1 n) {x : ℕ → ℝ}
    (hx : ∀ i ∈ Icc 1 n, x i = if i ∈ S then 2 * (i : ℝ) else i) :
    3 * ∑ i ∈ Icc 1 n, (i : ℝ) * x i = 4 * squares (Icc 1 n) ↔
      18 * ∑ i ∈ S, i ^ 2 = total n := by
  have eq : ∑ i ∈ Icc 1 n, (i : ℝ) * x i = squares (Icc 1 n) + squares S := by
    unfold squares
    rw [← inter_eq_right.mpr sub, ← sum_ite_mem, ← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [hx i hi]
    split <;> ring
  rw [eq, squares_cast, squares_cast, ← sum_sq]
  norm_cast
  omega

public theorem solution (n : ℕ) (hn : 0 < n) :
    (∃ x, Valid n x) ↔ n % 9 = 0 ∨ n % 9 = 4 ∨ n % 9 = 8 := by
  classical
  constructor
  · rintro ⟨x, h⟩
    obtain ⟨choice, eq⟩ := (valid_iff hn h.1).mp h
    let S := (Icc 1 n).filter (fun i => x i = 2 * i)
    have sub : S ⊆ Icc 1 n := filter_subset _ _
    have hx : ∀ i ∈ Icc 1 n, x i = if i ∈ S then 2 * (i : ℝ) else i := by
      intro i hi
      simp only [S, mem_filter, hi, true_and]
      split
      · assumption
      · next ne => exact (choice i hi).resolve_right ne
    exact residues ⟨S, sub, (doubled sub hx).mp eq⟩
  · intro good
    obtain ⟨S, sub, eq⟩ := construct n good
    let x (i : ℕ) : ℝ := if i ∈ S then 2 * (i : ℝ) else i
    have bnd : ∀ i ∈ Icc 1 n, (i : ℝ) ≤ x i ∧ x i ≤ 2 * i := by
      intro i _
      unfold x
      split <;> constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i]
    refine ⟨x, (valid_iff hn bnd).mpr ⟨?_, (doubled sub (x := x) (fun _ _ => rfl)).mpr eq⟩⟩
    intro i _
    unfold x
    split <;> simp

end Bariz.Turkey.TST2021.P6
