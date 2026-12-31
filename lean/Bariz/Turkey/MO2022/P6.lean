module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Bounds.Defs
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Turkey Mathematical Olympiad 2022, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2983570p26754353)

## Restatement

During a holiday a school with $2022$ students organizes one nonempty trip
each day, either to a museum or into nature. All trip sizes are different.
No student attends two trips of the same type, and no two students go on
two trips together. What is the maximum number of trips?

## Solution

**Answer.** $77$.

We count only trips with at least one participant. Suppose there are at
least $78$ trips. At most $29$ of them have fewer than $30$ participants,
so choose $49$ trips with at least $30$ participants each. These account
for at least
$$
30+31+\cdots+78=2646
$$
attendances. At least $2646-2022=624$ students therefore attended twice.
If $a$ of the chosen trips are museum trips and $b$ are nature trips,
each such student gives a different pair of trips. But
$a+b=49$ implies $ab\le24\cdot25=600$, a contradiction.

Conversely, arrange students in left-aligned rows of lengths
$$
1,2,\ldots,25,\quad 52,53,\ldots,77.
$$
This uses $2002$ students, leaving $20$ at home. Take each row on a nature
trip and each of the first $26$ columns on a museum trip. The column sizes
are $51,50,\ldots,26$, so all sizes from $1$ to $77$ occur once. A row
and a column meet in at most one student, as required. $\square$
-/

namespace Bariz.Turkey.MO2022.P6

open Finset

/-- Student labels are pairs of natural numbers. The school fixes which labels occur. -/
public abbrev Student := ℕ × ℕ

/-- Trips of one type, indexed by their distinct, positive attendance numbers. -/
public structure Trips (school : Finset Student) where
  sizes : Finset ℕ
  group : ℕ → Finset Student
  positive : ∀ i ∈ sizes, 0 < i
  size : ∀ i ∈ sizes, (group i).card = i
  members : ∀ i ∈ sizes, group i ⊆ school
  once : (↑sizes : Set ℕ).PairwiseDisjoint group

@[expose] public def Possible (n : ℕ) : Prop :=
  ∃ (school : Finset Student) (M N : Trips school), school.card = 2022 ∧
    Disjoint M.sizes N.sizes ∧ (M.sizes ∪ N.sizes).card = n ∧
    ∀ i ∈ M.sizes, ∀ j ∈ N.sizes, (M.group i ∩ N.group j).card ≤ 1

variable {school : Finset Student}

/-- Counting a collection of trips of one type counts each participant once. -/
private lemma attendance (M : Trips school) (A : Finset ℕ) (h : A ⊆ M.sizes) :
    A.biUnion M.group ⊆ school ∧ (A.biUnion M.group).card = ∑ i ∈ A, i := by
  constructor
  · intro x hx
    obtain ⟨i, hi, e⟩ := mem_biUnion.mp hx
    exact M.members i (h hi) e
  · have dis : (↑A : Set ℕ).PairwiseDisjoint M.group :=
      fun _ hi _ hj ne => M.once (h hi) (h hj) ne
    rw [card_biUnion dis]
    exact sum_congr rfl (fun i hi => M.size i (h hi))

private lemma overlap (M N : Trips school)
    (h : ∀ i ∈ M.sizes, ∀ j ∈ N.sizes, (M.group i ∩ N.group j).card ≤ 1)
    (A B : Finset ℕ) (ha : A ⊆ M.sizes) (hb : B ⊆ N.sizes) :
    (A.biUnion M.group ∩ B.biUnion N.group).card ≤ A.card * B.card := by
  let together (p : ℕ × ℕ) := M.group p.1 ∩ N.group p.2
  calc
    _ ≤ ((A ×ˢ B).biUnion together).card := by
      apply card_le_card
      intro x hx
      obtain ⟨hx, hy⟩ := mem_inter.mp hx
      obtain ⟨i, hi, e⟩ := mem_biUnion.mp hx
      obtain ⟨j, hj, f⟩ := mem_biUnion.mp hy
      exact mem_biUnion.mpr ⟨(i, j), mem_product.mpr ⟨hi, hj⟩, mem_inter.mpr ⟨e, f⟩⟩
    _ ≤ ∑ p ∈ A ×ˢ B, (together p).card := card_biUnion_le
    _ ≤ ∑ _p ∈ A ×ˢ B, 1 := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hi, hj⟩ := mem_product.mp hp
      exact h p.1 (ha hi) p.2 (hb hj)
    _ = _ := by simp

/-- Replacing missing sizes from 30 through 78 can only increase total attendance. -/
private lemma many (T : Finset ℕ) (size : T.card = 49) (lo : ∀ i ∈ T, 30 ≤ i) :
    2646 ≤ ∑ i ∈ T, i := by
  let I := Icc 30 78
  have ic : I.card = 49 := by decide +kernel
  have total : ∑ i ∈ I, i = 2646 := by decide +kernel
  have cmp : ∑ i ∈ I \ T, i ≤ ∑ i ∈ T \ I, i := by
    calc
      _ ≤ ∑ _i ∈ I \ T, 78 := sum_le_sum (fun i h => (mem_Icc.mp (mem_sdiff.mp h).1).2)
      _ ≤ ∑ _i ∈ T \ I, 78 := by
        rw [sum_const, sum_const, card_sdiff, card_sdiff, size, ic, inter_comm]
      _ ≤ _ := by
        apply sum_le_sum
        intro i hi
        obtain ⟨t, out⟩ := mem_sdiff.mp hi
        exact le_of_not_gt fun e => out (mem_Icc.mpr ⟨lo i t, e.le⟩)
  rw [← total, ← sum_inter_add_sum_sdiff I T, ← sum_inter_add_sum_sdiff T I, inter_comm I T]
  exact Nat.add_le_add_left cmp _

private lemma upper {n : ℕ} (h : Possible n) : n ≤ 77 := by
  obtain ⟨school, M, N, count, dis, size, meet⟩ := h
  by_contra! too
  have large := le_card_sdiff (Icc 1 29) (M.sizes ∪ N.sizes)
  rw [Nat.card_Icc, size] at large
  obtain ⟨T, sub, ht⟩ := exists_subset_card_eq
    (show 49 ≤ #((M.sizes ∪ N.sizes) \ Icc 1 29) by omega)
  have lower := many T ht (by
    intro i hi
    obtain ⟨mem, out⟩ := mem_sdiff.mp (sub hi)
    have pos : 0 < i := (mem_union.mp mem).elim (M.positive i) (N.positive i)
    exact le_of_not_gt fun lt => out (mem_Icc.mpr ⟨pos, by omega⟩))
  let A := T ∩ M.sizes
  let B := T ∩ N.sizes
  have split : T = A ∪ B := by
    unfold A B
    rw [← inter_union_distrib_left]
    exact (inter_eq_left.mpr (fun _ hi => (mem_sdiff.mp (sub hi)).1)).symm
  have ha : A ⊆ M.sizes := inter_subset_right
  have hb : B ⊆ N.sizes := inter_subset_right
  have apart : Disjoint A B := dis.mono ha hb
  rw [split, card_union_of_disjoint apart] at ht
  rw [split, sum_union apart] at lower
  obtain ⟨memA, sa⟩ := attendance M A ha
  obtain ⟨memB, sb⟩ := attendance N B hb
  have union := card_le_card (union_subset memA memB)
  have inter := overlap M N meet A B ha hb
  have prod : A.card * B.card ≤ 600 := by
    have am : 4 * (A.card * B.card) ≤ (A.card + B.card) ^ 2 := by
      have h : (4 : ℤ) * (A.card * B.card) ≤ (A.card + B.card : ℤ) ^ 2 := by
        linarith only [sq_nonneg ((A.card : ℤ) - B.card)]
      exact_mod_cast h
    rw [ht] at am
    omega
  have total := card_union_add_card_inter (A.biUnion M.group) (B.biUnion N.group)
  omega

/-! ### The rows and columns construction -/

private def rows := Icc 1 25 ∪ Icc 52 77
private def columns := Icc 26 51

private def row (i : ℕ) : Finset Student := {i} ×ˢ range i
private def col (j : ℕ) : Finset Student := rows.filter (51 - j < ·) ×ˢ {51 - j}

private lemma row_once : (↑rows : Set ℕ).PairwiseDisjoint row := by
  intro i _ j _ ne
  change Disjoint (row i) (row j)
  rw [disjoint_left]
  rintro ⟨a, b⟩
  simp [row]
  omega

private def home : Finset Student := {0} ×ˢ range 20
private def pupils : Finset Student := rows.biUnion row ∪ home

private lemma school_size : pupils.card = 2022 := by
  have dis : Disjoint (rows.biUnion row) home := by
    rw [disjoint_left]
    rintro ⟨a, b⟩ h
    simp only [mem_biUnion] at h
    obtain ⟨i, hi, e⟩ := h
    simp [row] at e
    simp [rows] at hi
    simp [home]
    omega
  have sum : ∑ i ∈ rows, i = 2002 := by decide +kernel
  rw [pupils, card_union_of_disjoint dis, card_biUnion row_once]
  simp [row, home, sum]

private def nature : Trips pupils where
  sizes := rows
  group := row
  positive i hi := by simp [rows] at hi; omega
  size i _ := by simp [row]
  members i hi := fun _ h => mem_union_left _ (mem_biUnion.mpr ⟨i, hi, h⟩)
  once := row_once

private def museum : Trips pupils where
  sizes := columns
  group := col
  positive i hi := by simp [columns] at hi; omega
  size j hj := by
    obtain ⟨lo, hi⟩ := mem_Icc.mp hj
    have shape : rows.filter (51 - j < ·) = Icc (52 - j) 25 ∪ Icc 52 77 := by
      ext
      simp [rows]
      omega
    have dis : Disjoint (Icc (52 - j) 25) (Icc 52 77) := by
      simp only [disjoint_left, mem_Icc]
      omega
    rw [col, card_product, shape, card_union_of_disjoint dis, Nat.card_Icc, Nat.card_Icc,
      card_singleton, mul_one]
    omega
  members j _ := by
    rintro ⟨i, c⟩ h
    simp only [col, mem_product, mem_filter, mem_singleton] at h
    apply mem_union_left
    exact mem_biUnion.mpr ⟨i, h.1.1, by simp [row, h.2, h.1.2]⟩
  once := by
    intro i hi j hj ne
    have bound := (mem_Icc.mp hi).2
    have bound' := (mem_Icc.mp hj).2
    change Disjoint (col i) (col j)
    rw [disjoint_left]
    rintro ⟨a, b⟩
    simp [col]
    omega

private lemma construction : Possible 77 := by
  refine ⟨pupils, museum, nature, school_size, ?_, ?_, ?_⟩
  · simp only [museum, nature, columns, rows, disjoint_left, mem_Icc, mem_union]
    omega
  · change (columns ∪ rows).card = 77
    decide +kernel
  · intro j _ i _
    rw [card_le_one]
    rintro ⟨a, b⟩ h ⟨c, d⟩ e
    simp [museum, nature, col, row] at h e
    exact Prod.ext (by simp; omega) (by simp; omega)

public theorem solution : IsGreatest {n | Possible n} 77 :=
  ⟨construction, fun _ h => upper h⟩

end Bariz.Turkey.MO2022.P6
