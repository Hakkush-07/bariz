module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.ByContra

/-!
# Turkey Mathematical Olympiad 2018, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1747664p11382480)

## Restatement

There are $2018$ empty boxes. Yazan and Bozan take turns, starting with
Yazan, and make $2016$ moves each. In each move a player writes down
an unordered pair of distinct boxes that has not been written down before.

Bozan then numbers the $4032$ pairs from $1$ to $4032$ in any order.
For each $k$, he puts $k$ balls into each of the two boxes in pair $k$.
Can Bozan guarantee that all the boxes end up with different numbers
of balls?

## Solution

**Answer.** Yes.

Choose a box $X$ from Yazan's first pair. On every turn Bozan writes
down an unused pair containing $X$ if possible and any unused pair
otherwise. There are only $2016$ pairs containing $X$ left after
Yazan's first move, so all $2017$ such pairs will be on the board.

Number the other $2015$ pairs arbitrarily from $1$ to $2015$. Order
the boxes other than $X$ by the number of balls they receive from
these pairs, breaking ties arbitrarily. In this order, give their
pairs with $X$ the numbers $2016,\ldots,4032$. Their final totals
are now strictly increasing.

Finally $X$ receives at least $2017\cdot2016$ balls, while every
other box receives at most $2015^2+4032<2017\cdot2016$. $\square$
-/

namespace Bariz.Turkey.MO2018.P6

open Finset

public abbrev Box := Fin 2018
public abbrev Edge := Finset Box
public abbrev Board := Finset Edge

@[expose] public def total (G : Board) (f : Edge → ℕ) (v : Box) :=
  ∑ e ∈ G, if v ∈ e then f e else 0

/-- There are 4032 pairs, so distinct numbers in this range use every label. -/
@[expose] public def Finish (G : Board) : Prop :=
  G.card = 4032 ∧ ∃ f : Edge → ℕ,
    (∀ e ∈ G, 1 ≤ f e ∧ f e ≤ 4032) ∧ Set.InjOn f G ∧ Function.Injective (total G f)

@[expose] public def Legal (G : Board) (e : Edge) := e.card = 2 ∧ e ∉ G

/-- With k complete rounds left, Bozan can reply to each possible move by Yazan. -/
@[expose] public def Wins : ℕ → Board → Prop
  | 0, G => Finish G
  | k + 1, G => ∀ e, Legal G e → ∃ d, Legal (insert e G) d ∧ Wins k (insert d (insert e G))

private def leaves (x : Box) := univ.erase x
private def star (x : Box) : Board := (leaves x).image (fun i => {x, i})

private lemma count_leaves (x : Box) : (leaves x).card = 2017 := by
  rw [leaves, card_erase_of_mem (mem_univ _), card_fin]

private lemma spokes (x : Box) :
    Set.InjOn (fun i => ({x, i} : Edge)) (leaves x) := by
  intro i hi j _ eq
  change ({x, i} : Edge) = {x, j} at eq
  have mem : i ∈ ({x, j} : Edge) := eq ▸ (show i ∈ ({x, i} : Edge) by simp)
  exact mem_singleton.mp ((mem_insert.mp mem).resolve_left (mem_erase.mp hi).1)

private lemma count_star (x : Box) : (star x).card = 2017 := by
  rw [star, card_image_of_injOn (spokes x), count_leaves]

private lemma pair {e : Edge} {x : Box} (h : e ∈ star x) : e.card = 2 := by
  obtain ⟨i, hi, rfl⟩ := mem_image.mp h
  exact card_pair (Ne.symm (mem_erase.mp hi).1)

/-- Break ties in the number of balls by the index of the box. -/
private def key (w : Box → ℕ) (i : Box) := 2018 * w i + i.val

private def rank (x : Box) (w : Box → ℕ) (i : Box) :=
  ((leaves x).filter fun j => key w j < key w i).card

private lemma rank_lt {x i : Box} (hi : i ∈ leaves x) (w : Box → ℕ) : rank x w i < 2017 := by
  rw [← count_leaves x]
  apply card_lt_card
  exact ⟨filter_subset .., fun back => lt_irrefl _ (mem_filter.mp (back hi)).2⟩

private lemma increasing {x i j : Box} {w : Box → ℕ} (hi : i ∈ leaves x)
    (less : key w i < key w j) : rank x w i < rank x w j := by
  apply card_lt_card
  constructor
  · intro k hk
    obtain ⟨mem, lt⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨mem, lt.trans less⟩
  · intro back
    exact lt_irrefl _ (mem_filter.mp (back (mem_filter.mpr ⟨hi, less⟩))).2

/-- Both the added labels and the resulting totals distinguish all leaves. -/
private lemma ordered {x i j : Box} (hi : i ∈ leaves x) (hj : j ∈ leaves x)
    (ne : i ≠ j) (w : Box → ℕ) :
    rank x w i ≠ rank x w j ∧ w i + (2016 + rank x w i) ≠ w j + (2016 + rank x w j) := by
  rcases lt_trichotomy (key w i) (key w j) with lt | eq | gt
  · have := increasing hi lt
    unfold key at lt
    omega
  · unfold key at eq
    have diff : i.val ≠ j.val := fun e => ne (Fin.ext e)
    rcases lt_trichotomy (w i) (w j) with h | h | h <;> omega
  · have := increasing hj gt
    unfold key at gt
    omega

private lemma enumerate (H : Board) (size : H.card = 2015) :
    ∃ f : Edge → ℕ, (∀ e ∈ H, 1 ≤ f e ∧ f e ≤ 2015) ∧ Set.InjOn f H := by
  classical
  let f (e : Edge) := if h : e ∈ H then (H.equivFin ⟨e, h⟩).val + 1 else 0
  refine ⟨f, ?_, ?_⟩
  · intro e he
    have := (H.equivFin ⟨e, he⟩).isLt
    simp only [f, dite_eq_left he]
    omega
  · intro e he d hd eq
    simp only [f, dite_eq_left (show e ∈ H from he), dite_eq_left (show d ∈ H from hd),
      Nat.add_right_cancel_iff] at eq
    exact congrArg Subtype.val (H.equivFin.injective (Fin.ext eq))

private lemma label {G : Board} {x : Box} (size : G.card = 4032) (sub : star x ⊆ G) :
    Finish G := by
  let H := G \ star x
  have small : H.card = 2015 := by
    unfold H
    rw [card_sdiff_of_subset sub, count_star, size]
  obtain ⟨f, hf, inj⟩ := enumerate H small
  let w := total H f
  let g (e : Edge) := if e ∈ H then f e else 2016 + ∑ i ∈ e.erase x, rank x w i
  have plain (e) (he : e ∈ H) : g e = f e := ite_eq_left he
  have special (i) (hi : i ∈ leaves x) : g {x, i} = 2016 + rank x w i := by
    have out : ({x, i} : Edge) ∉ H := fun h =>
      (mem_sdiff.mp h).2 (mem_image.mpr ⟨i, hi, rfl⟩)
    have ne := (mem_erase.mp hi).1
    simp [g, out, erase_insert (show x ∉ ({i} : Edge) by simp [Ne.symm ne])]
  have casesG (e) (he : e ∈ G) : e ∈ H ∨ ∃ i ∈ leaves x, ({x, i} : Edge) = e :=
    (or_iff_not_imp_left.mpr fun h => mem_image.mp
      (by_contra fun miss => h (mem_sdiff.mpr ⟨he, miss⟩) : e ∈ star x))
  have sum (i : Box) : total G g i = w i + total (star x) g i := by
    have dis : Disjoint H (star x) := sdiff_disjoint
    have union : H ∪ star x = G := sdiff_union_of_subset sub
    unfold w total
    rw [← union, sum_union dis]
    congr 1
    exact sum_congr rfl fun e he => by rw [plain e he]
  have leaf (i) (hi : i ∈ leaves x) : total G g i = w i + (2016 + rank x w i) := by
    rw [sum, total, star, sum_image (spokes x)]
    have ne := (mem_erase.mp hi).1
    simp only [mem_insert, mem_singleton, ne, false_or, sum_ite_eq, ite_eq_left hi, special i hi]
  have high : 2017 * 2016 ≤ total G g x := by
    rw [sum]
    apply le_add_left
    rw [total, star, sum_image (spokes x)]
    have base : (∑ _i ∈ leaves x, 2016 : ℕ) = 2017 * 2016 := by
      rw [sum_const_nat (m := 2016) (fun _ _ => rfl), count_leaves]
    rw [← base]
    apply sum_le_sum
    intro i hi
    rw [ite_eq_left (mem_insert_self ..), special i hi]
    omega
  have low (i) (hi : i ∈ leaves x) : total G g i < total G g x := by
    have bound : w i ≤ ∑ _e ∈ H, 2015 := by
      apply sum_le_sum
      intro e he
      have := (hf e he).2
      split <;> omega
    rw [sum_const_nat (m := 2015) (fun _ _ => rfl), small] at bound
    rw [leaf i hi]
    have := rank_lt hi w
    omega
  refine ⟨size, g, ?_, ?_, ?_⟩
  · intro e he
    rcases casesG e he with old | ⟨i, hi, rfl⟩
    · rw [plain e old]
      have := hf e old
      omega
    · rw [special i hi]
      have := rank_lt hi w
      omega
  · intro e he d hd eq
    rcases casesG e he with old | ⟨i, hi, rfl⟩ <;>
      rcases casesG d hd with old' | ⟨j, hj, rfl⟩
    · rw [plain e old, plain d old'] at eq
      exact inj old old' eq
    · rw [plain e old, special j hj] at eq
      have := hf e old
      omega
    · rw [special i hi, plain d old'] at eq
      have := hf d old'
      omega
    · rw [special i hi, special j hj] at eq
      have same : i = j := by
        by_contra ne
        have := (ordered hi hj ne w).1
        omega
      rw [same]
  · intro i j eq
    by_cases ix : i = x
    · subst i
      by_contra ne
      exact (low j (mem_erase.mpr ⟨Ne.symm ne, mem_univ _⟩)).ne eq.symm
    have hi : i ∈ leaves x := mem_erase.mpr ⟨ix, mem_univ _⟩
    by_cases jx : j = x
    · subst j
      exact ((low i hi).ne eq).elim
    have hj : j ∈ leaves x := mem_erase.mpr ⟨jx, mem_univ _⟩
    rw [leaf i hi, leaf j hj] at eq
    exact by_contra fun ne => (ordered hi hj ne w).2 eq

private lemma available {G : Board} (h : G.card < 4032) : ∃ d, Legal G d := by
  have fewer : G.card < ((univ : Finset Box).powersetCard 2).card := by
    rw [card_powersetCard, card_fin, Nat.choose_two_right]
    omega
  obtain ⟨e, he, fresh⟩ := exists_mem_notMem_of_card_lt_card fewer
  exact ⟨e, (mem_powersetCard.mp he).2, fresh⟩

/-- After Yazan's turn, take a missing spoke if one is available. -/
private lemma reply {G : Board} {x : Box} {k : ℕ}
    (room : G.card < 4032) (left : (star x \ G).card ≤ k + 1) :
    ∃ d, Legal G d ∧ (star x \ insert d G).card ≤ k := by
  by_cases h : (star x \ G).Nonempty
  · obtain ⟨e, he⟩ := h
    refine ⟨e, ⟨pair (mem_sdiff.mp he).1, (mem_sdiff.mp he).2⟩, ?_⟩
    rw [sdiff_insert, card_erase_of_mem he]
    omega
  · obtain ⟨e, he⟩ := available room
    exact ⟨e, he, by simp [sdiff_insert, not_nonempty_iff_eq_empty.mp h]⟩

/-- Once there are at most as many missing spokes as rounds, the strategy succeeds. -/
private lemma force (x : Box) (k : ℕ) (G : Board)
    (size : G.card + 2 * k = 4032) (left : (star x \ G).card ≤ k) : Wins k G := by
  induction k generalizing G with
  | zero =>
    have empty : star x \ G = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero left)
    exact label (by omega) (sdiff_eq_empty_iff_subset.mp empty)
  | succ k ih =>
    rw [Wins]
    intro e he
    have more := card_insert_of_notMem he.2
    have le : (star x \ insert e G).card ≤ k + 1 :=
      (card_le_card (sdiff_subset_sdiff (Subset.refl _) (subset_insert _ _))).trans left
    obtain ⟨d, hd, enough⟩ := reply (by omega) le
    refine ⟨d, hd, ih _ ?_ enough⟩
    rw [card_insert_of_notMem hd.2]
    omega

public theorem solution : Wins 2016 ∅ := by
  rw [show 2016 = 2015 + 1 by rfl, Wins]
  intro e he
  obtain ⟨x, i, ne, rfl⟩ := card_eq_two.mp he.1
  have mem : ({x, i} : Edge) ∈ star x :=
    mem_image.mpr ⟨i, mem_erase.mpr ⟨ne.symm, mem_univ _⟩, rfl⟩
  have left : (star x \ insert ({x, i} : Edge) ∅).card ≤ 2015 + 1 := by
    rw [sdiff_insert, sdiff_empty, card_erase_of_mem mem, count_star]
  obtain ⟨d, hd, enough⟩ := reply (by simp) left
  refine ⟨d, hd, force x 2015 _ ?_ enough⟩
  rw [card_insert_of_notMem hd.2, card_insert_of_notMem he.2, card_empty]

end Bariz.Turkey.MO2018.P6
