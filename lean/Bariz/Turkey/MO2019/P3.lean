module

public import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Turkey Mathematical Olympiad 2019, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1974664p13698434)

## Restatement

There are $2019$ students in a school. Each student club has an advisory
board consisting of $12$ members of the club. A group can hold a
meeting of a club if and only if everyone in the group belongs to the
club and the entire board is present. Every group of at least $12$
students can hold a meeting of exactly one club. Determine all possible
numbers of clubs with exactly $27$ members.

## Solution

**Answer.** $\binom{2003}{11}$.

Each group of $12$ students is the board of exactly one club. Let $a_j$
be the number of clubs with $j$ members apart from the board. Counting
meetings with $12+r$ participants in two ways gives
$$
\sum_{j=r}^{2007}\binom jr a_j=\binom{2019}{12+r}.
$$
Taking $r=2007,2006,\ldots,0$ in turn determines all the $a_j$, since
the coefficient of $a_r$ is $1$.

Thus it suffices to count in one example. Number the students from
$1$ to $2019$. For each board, let the other members of its club be
all students whose numbers are greater than every number on the board.
This works since the board of any meeting consists of the $12$ students
present with the smallest numbers.

A club has $27$ members precisely when the largest number on its board
is $2019-15=2004$. We can choose the remaining $11$ board members in
$\binom{2003}{11}$ ways. $\square$
-/

namespace Bariz.Turkey.MO2019.P3

open Finset

/-- Students are numbered from 0. Each k-set b is itself a meeting,
so it is the board of exactly one club, with membership list M b. -/
@[expose] public def Valid (n k : ℕ) (M : Finset ℕ → Finset ℕ) : Prop :=
  (∀ b ∈ (range n).powersetCard k, b ⊆ M b ∧ M b ⊆ range n) ∧
  ∀ s ⊆ range n, k ≤ s.card → ∃! b, b ∈ (range n).powersetCard k ∧ b ⊆ s ∧ s ⊆ M b

@[expose] public def count (n k : ℕ) (M : Finset ℕ → Finset ℕ) (size : ℕ) :=
  (((range n).powersetCard k).filter fun b => (M b).card = size).card

variable {n k : ℕ} {M N : Finset ℕ → Finset ℕ}

/-- Count meetings of size k + r, first by board, then by club size. -/
private lemma meetings (h : Valid n k M) (r : ℕ) :
    ∑ j ∈ range (n + 1), count n k M (k + j) * j.choose r = n.choose (k + r) := by
  let boards := (range n).powersetCard k
  let groups := (range n).powersetCard (k + r)
  let attend (b : Finset ℕ) := groups.filter (fun s => b ⊆ s ∧ s ⊆ M b)
  have cover : boards.biUnion attend = groups := by
    ext s
    rw [mem_biUnion]
    constructor
    · rintro ⟨b, _, hs⟩
      exact (mem_filter.mp hs).1
    · intro hs
      obtain ⟨sub, sz⟩ := mem_powersetCard.mp hs
      obtain ⟨b, ⟨hb, incl⟩, _⟩ := h.2 s sub (by omega)
      exact ⟨b, hb, mem_filter.mpr ⟨hs, incl⟩⟩
  have unique : (boards : Set (Finset ℕ)).PairwiseDisjoint attend := by
    intro b hb c hc ne
    apply disjoint_left.mpr
    intro s sb sc
    obtain ⟨hs, ib⟩ := mem_filter.mp sb
    obtain ⟨sub, sz⟩ := mem_powersetCard.mp hs
    exact ne ((h.2 s sub (by omega)).unique ⟨hb, ib⟩ ⟨hc, (mem_filter.mp sc).2⟩)
  have localCount (b) (hb : b ∈ boards) :
      (attend b).card = ((M b).card - k).choose r := by
    obtain ⟨bm, mn⟩ := h.1 b hb
    have bk := (mem_powersetCard.mp hb).2
    rw [← bk, ← card_sdiff_of_subset bm, ← card_powersetCard]
    refine card_bij' (fun s _ => s \ b) (fun t _ => b ∪ t) ?_ ?_ ?_ ?_
    · intro s hs
      obtain ⟨hg, bs, sm⟩ := mem_filter.mp hs
      have sz := (mem_powersetCard.mp hg).2
      refine mem_powersetCard.mpr ⟨fun x hx => ?_, by rw [card_sdiff_of_subset bs]; omega⟩
      exact mem_sdiff.mpr ⟨sm (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
    · intro t ht
      obtain ⟨sub, sz⟩ := mem_powersetCard.mp ht
      have incl := union_subset bm (sub.trans sdiff_subset)
      have dis : Disjoint b t := disjoint_sdiff.mono_right sub
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨incl.trans mn, ?_⟩, subset_union_left, incl⟩
      rw [card_union_of_disjoint dis, bk, sz]
    · intro s hs
      exact union_sdiff_of_subset (mem_filter.mp hs).2.1
    · intro t ht
      exact union_sdiff_cancel_left (disjoint_sdiff.mono_right (mem_powersetCard.mp ht).1)
  have bound (b) (hb : b ∈ boards) : (M b).card - k ∈ range (n + 1) := by
    have le := card_le_card (h.1 b hb).2
    rw [card_range] at le
    exact mem_range.mpr (by omega)
  calc
    _ = ∑ j ∈ range (n + 1), ∑ b ∈ boards with (M b).card - k = j, (attend b).card := by
      apply sum_congr rfl
      intro j _
      have eq : boards.filter (fun b => (M b).card - k = j) =
          boards.filter (fun b => (M b).card = k + j) := by
        ext b
        simp only [mem_filter]
        apply and_congr_right
        intro hb
        have := card_le_card (h.1 b hb).1
        have := (mem_powersetCard.mp hb).2
        omega
      change (boards.filter fun b => (M b).card = k + j).card * _ = _
      rw [← eq]
      symm
      apply sum_const_nat
      intro b hb
      obtain ⟨mem, sz⟩ := mem_filter.mp hb
      rw [localCount b mem, sz]
    _ = ∑ b ∈ boards, (attend b).card := sum_fiberwise_of_maps_to bound _
    _ = groups.card := by rw [← card_biUnion unique, cover]
    _ = _ := by simp [groups, card_powersetCard]

/-- At the largest index where two answers differ, only the diagonal term remains. -/
private lemma determined (h : Valid n k M) (g : Valid n k N) {r : ℕ} (hr : r ≤ n) :
    count n k M (k + r) = count n k N (k + r) := by
  let bad := (range (n + 1)).filter fun i => count n k M (k + i) ≠ count n k N (k + i)
  by_contra ne
  obtain ⟨j, hj, largest⟩ := exists_max_image bad id
    ⟨r, mem_filter.mpr ⟨mem_range.mpr (by omega), ne⟩⟩
  obtain ⟨mem, diff⟩ := mem_filter.mp hj
  have eq := (meetings h j).trans (meetings g j).symm
  rw [← add_sum_erase _ _ mem, ← add_sum_erase _ (fun i => count n k N (k + i) * i.choose j) mem,
    Nat.choose_self, mul_one, mul_one] at eq
  apply diff
  apply Nat.add_right_cancel (m := ∑ i ∈ (range (n + 1)).erase j, count n k N (k + i) * i.choose j)
  refine Eq.trans ?_ eq
  congr 1
  apply sum_congr rfl
  intro i hi
  obtain ⟨ij, hmem⟩ := mem_erase.mp hi
  by_cases lt : i < j
  · rw [Nat.choose_eq_zero_of_lt lt, Nat.mul_zero, Nat.mul_zero]
  · have same : count n k M (k + i) = count n k N (k + i) := by
      by_contra d
      have le : i ≤ j := largest i (mem_filter.mpr ⟨hmem, d⟩)
      omega
    rw [same]

/-- The club of a board b admits every student numbered above b's maximum. -/
private def ordered (n : ℕ) (b : Finset ℕ) :=
  b ∪ (range n \ range (b.sup id + 1))

private lemma largest_mem {b : Finset ℕ} (hb : b.card = k + 1) : b.sup id ∈ b := by
  have ne : b.Nonempty := card_pos.mp (by omega)
  obtain ⟨y, hy, eq⟩ := sup_mem_of_nonempty (f := id) ne
  change y = b.sup id at eq
  exact eq ▸ hy

private lemma initial (n k : ℕ) : Valid n (k + 1) (ordered n) := by
  constructor
  · intro b hb
    exact ⟨subset_union_left, union_subset (mem_powersetCard.mp hb).1 sdiff_subset⟩
  intro s sn hs
  -- The k students with the smallest numbers minimize their sum.
  obtain ⟨b, hb, best⟩ := exists_min_image (s.powersetCard (k + 1))
    (fun t => ∑ i ∈ t, i) (powersetCard_nonempty.mpr hs)
  obtain ⟨bs, bk⟩ := mem_powersetCard.mp hb
  have contains : s ⊆ ordered n b := by
    intro x hx
    by_cases xb : x ∈ b
    · exact mem_union_left _ xb
    apply mem_union_right
    refine mem_sdiff.mpr ⟨sn hx, ?_⟩
    intro small
    have ly := mem_range.mp small
    let y := b.sup id
    have yb : y ∈ b := largest_mem bk
    have lt : x < y := by
      have ne : x ≠ y := fun e => xb (e.symm ▸ yb)
      omega
    have missing : x ∉ b.erase y := fun h => xb (mem_of_mem_erase h)
    have alt : insert x (b.erase y) ∈ s.powersetCard (k + 1) := by
      refine mem_powersetCard.mpr ⟨insert_subset hx ((erase_subset _ _).trans bs), ?_⟩
      rw [card_insert_of_notMem missing, card_erase_of_mem yb]
      omega
    have le := best _ alt
    rw [sum_insert missing, ← sum_erase_add b (fun i => i) (a := y) yb] at le
    omega
  refine ⟨b, ⟨mem_powersetCard.mpr ⟨bs.trans sn, bk⟩, bs, contains⟩, ?_⟩
  rintro c ⟨hc, cs, incl⟩
  have ck := (mem_powersetCard.mp hc).2
  have sub {a d : Finset ℕ} (ha : a ⊆ s) (hd : s ⊆ ordered n d)
      (le : a.sup id ≤ d.sup id) : a ⊆ d := by
    intro i hi
    rcases mem_union.mp (hd (ha hi)) with mem | mem
    · exact mem
    · have il : i ≤ a.sup id := le_sup (f := id) hi
      exact ((mem_sdiff.mp mem).2 (mem_range.mpr (by omega))).elim
  rcases le_total (c.sup id) (b.sup id) with le | le
  · exact eq_of_subset_of_card_le (sub cs contains le) (by omega)
  · exact (eq_of_subset_of_card_le (sub bs incl le) (by omega)).symm

/-- Fixing the number r outside the board fixes the highest board number.
The other k board members can be chosen freely below it. -/
private lemma attained (k : ℕ) {r : ℕ} (hr : r < n) :
    count n (k + 1) (ordered n) (k + 1 + r) = (n - r - 1).choose k := by
  let p := n - r - 1
  have pn : p < n := by omega
  have size (b : Finset ℕ) (hb : b ∈ (range n).powersetCard (k + 1)) :
      (ordered n b).card = k + 1 + r ↔ b.sup id = p := by
    obtain ⟨bn, bk⟩ := mem_powersetCard.mp hb
    have upper : b.sup id < n := mem_range.mp (bn (largest_mem bk))
    have sub : b ⊆ range (b.sup id + 1) := by
      intro i hi
      exact mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hi))
    unfold ordered
    rw [card_union_of_disjoint (disjoint_sdiff.mono_left sub), bk,
      card_sdiff_of_subset (range_mono upper), card_range, card_range]
    omega
  unfold count
  change _ = p.choose k
  rw [← card_range p, ← card_powersetCard]
  refine card_bij' (fun b _ => b.erase p) (fun t _ => insert p t) ?_ ?_ ?_ ?_
  · intro b hb
    obtain ⟨mem, sz⟩ := mem_filter.mp hb
    have bp := (size b mem).mp sz
    have bk := (mem_powersetCard.mp mem).2
    have pb : p ∈ b := bp ▸ largest_mem bk
    refine mem_powersetCard.mpr ⟨?_, by rw [card_erase_of_mem pb, bk]; rfl⟩
    intro x hx
    obtain ⟨ne, xb⟩ := mem_erase.mp hx
    have le : x ≤ b.sup id := le_sup (f := id) xb
    exact mem_range.mpr (by omega)
  · intro t ht
    obtain ⟨tp, tk⟩ := mem_powersetCard.mp ht
    have pt : p ∉ t := fun h => (lt_irrefl p) (mem_range.mp (tp h))
    have hb : insert p t ∈ (range n).powersetCard (k + 1) := by
      refine mem_powersetCard.mpr ⟨insert_subset (mem_range.mpr pn)
        (tp.trans (range_mono pn.le)), ?_⟩
      rw [card_insert_of_notMem pt, tk]
    refine mem_filter.mpr ⟨hb, (size _ hb).mpr ?_⟩
    rw [sup_insert, id_eq]
    exact sup_eq_left.mpr (Finset.sup_le fun _ hi => (mem_range.mp (tp hi)).le)
  · intro b hb
    obtain ⟨mem, sz⟩ := mem_filter.mp hb
    apply insert_erase
    rw [← (size b mem).mp sz]
    exact largest_mem (mem_powersetCard.mp mem).2
  · intro t ht
    apply erase_insert
    exact fun h => (lt_irrefl p) (mem_range.mp ((mem_powersetCard.mp ht).1 h))

public theorem possible (n k r x : ℕ) (hr : r < n) :
    (∃ M, Valid n (k + 1) M ∧ count n (k + 1) M (k + 1 + r) = x) ↔ x = (n - r - 1).choose k := by
  constructor
  · rintro ⟨M, h, rfl⟩
    exact (determined h (initial n k) hr.le).trans (attained k hr)
  · rintro rfl
    exact ⟨ordered n, initial n k, attained k hr⟩

public theorem solution (x : ℕ) :
    (∃ M, Valid 2019 12 M ∧ count 2019 12 M 27 = x) ↔ x = Nat.choose 2003 11 :=
  possible 2019 11 15 x (by decide)

end Bariz.Turkey.MO2019.P3
