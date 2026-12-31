module

public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Bounds.Defs
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith

/-!
# Turkey Junior Mathematical Olympiad 2012, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h512073p2875074)

## Restatement

Each of $2012$ bags contains a positive finite number of coloured balls.
Find the least $k$ such that, whatever the contents of the bags, they can be
distributed among $k$ boxes with each box satisfying at least one of the
following conditions.

(i) There is a colour present in every bag in the box.

(ii) Each bag in the box contains a colour absent from every other bag
in that box.

## Solution

**Answer.** $62$.

Write $T_k=1+2+\cdots+k$. We show that $k$ boxes suffice for any collection
of fewer than $T_{k+1}$ bags.

First suppose no colour occurs in more than $k$ bags. Choose as few bags
as possible that together contain all the colours present. Put this group
in one box. Each chosen bag has a colour present in no other chosen bag,
since otherwise we could have left it out. Every colour now occurs in at
most $k-1$ remaining bags. Repeating the procedure empties the collection
in at most $k$ steps.

For the general case, use induction on $k$, starting with zero boxes and
no bags. If the preceding argument does not apply, some colour occurs in
at least $k+1$ bags. Put all these bags together in one box. There remain
fewer than $T_{k+1}-(k+1)=T_k$ bags, so the induction hypothesis applies.

Conversely, take $T_k$ bags containing one ball each, with $i$ bags of
colour $i$ for $1\le i\le k$. With fewer than $k$ boxes some box receives
at least two bags of colour $k$. This box fails (ii), so by (i) it can
contain no other colour. The first $k-1$ colours therefore have fewer
than $k-1$ boxes available. Continuing in this way gives a contradiction.
Adding more bags cannot help, since either condition survives the removal
of bags.

As $T_{62}=1953\le2012<2016=T_{63}$, the result follows. $\square$

## Formalization

A bag is identified by a label and its contents by the set of colours
present in it. Multiplicities inside a bag do not affect either condition.
-/

namespace Bariz.Turkey.JMO2012.P4

open Finset

variable {α : Type} {A : α → Finset ℕ} {S T : Finset α} {k : ℕ}

/-- Each box may meet either requirement, independently of the others. -/
@[expose] public def Good (A : α → Finset ℕ) (S : Finset α) : Prop :=
  (∃ c, ∀ i ∈ S, c ∈ A i) ∨ ∀ i ∈ S, ∃ c ∈ A i, ∀ j ∈ S, c ∈ A j → j = i

@[expose] public def Pack (A : α → Finset ℕ) (S : Finset α) (k : ℕ) : Prop :=
  ∃ f : α → ℕ, (∀ i ∈ S, f i < k) ∧ ∀ b, Good A (S.filter (fun i => f i = b))

@[expose] public def Enough (n k : ℕ) : Prop :=
  ∀ {α : Type} (A : α → Finset ℕ) (S : Finset α), S.card = n →
    (∀ i ∈ S, (A i).Nonempty) → Pack A S k

private lemma restrict (h : Good A S) (sub : T ⊆ S) : Good A T := by
  rcases h with ⟨c, h⟩ | h
  · exact .inl ⟨c, fun i hi => h i (sub hi)⟩
  · right
    intro i hi
    obtain ⟨c, hc, alone⟩ := h i (sub hi)
    exact ⟨c, hc, fun j hj => alone j (sub hj)⟩

private lemma addBox [DecidableEq α] (good : Good A T) (rest : Pack A (S \ T) k) :
    Pack A S (k + 1) := by
  obtain ⟨f, hf, h⟩ := rest
  refine ⟨fun i => if i ∈ T then k else f i, fun i hi => ?_, fun b => ?_⟩
  · dsimp only
    split
    · omega
    · exact Nat.lt_succ_of_lt (hf i (mem_sdiff.mpr ⟨hi, by assumption⟩))
  by_cases last : b = k
  · apply restrict good
    intro i hi
    obtain ⟨mem, eq⟩ := mem_filter.mp hi
    dsimp only at eq
    by_contra no
    have lt := hf i (mem_sdiff.mpr ⟨mem, no⟩)
    rw [ite_eq_right no] at eq
    omega
  · apply restrict (h b)
    intro i hi
    obtain ⟨mem, eq⟩ := mem_filter.mp hi
    dsimp only at eq
    have no : i ∉ T := by intro u; rw [ite_eq_left u] at eq; exact last eq.symm
    rw [ite_eq_right no] at eq
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem, no⟩, eq⟩

private def bags (A : α → Finset ℕ) (S : Finset α) (c : ℕ) := S.filter (fun i => c ∈ A i)

private def Covers (A : α → Finset ℕ) (S T : Finset α) : Prop :=
  ∀ c, (bags A S c).Nonempty → (bags A T c).Nonempty

private lemma minimal (A : α → Finset ℕ) (S : Finset α) :
    ∃ T ⊆ S, Covers A S T ∧ Good A T := by
  classical
  let C := S.powerset.filter (Covers A S)
  have h : S ∈ C := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl S), fun _ => id⟩
  obtain ⟨T, ht, best⟩ := exists_min_image C card ⟨S, h⟩
  obtain ⟨sub, cov⟩ := mem_filter.mp ht
  refine ⟨T, mem_powerset.mp sub, cov, .inr (fun i hi => ?_)⟩
  have fail : ¬Covers A S (T.erase i) := by
    intro h'
    have inC : T.erase i ∈ C := mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset _ _).trans (mem_powerset.mp sub)), h'⟩
    exact (card_erase_lt_of_mem hi).not_ge (best _ inC)
  unfold Covers at fail
  push Not at fail
  obtain ⟨c, present, missing⟩ := fail
  have alone (j : α) (hj : j ∈ T) (hc : c ∈ A j) : j = i := by
    by_contra ne
    apply not_nonempty_iff_eq_empty.mpr missing
    exact ⟨j, mem_filter.mpr ⟨mem_erase.mpr ⟨ne, hj⟩, hc⟩⟩
  obtain ⟨j, hj⟩ := cov c present
  obtain ⟨hj, hc⟩ := mem_filter.mp hj
  exact ⟨c, alone j hj hc ▸ hc, alone⟩

private lemma sparse (filled : ∀ i ∈ S, (A i).Nonempty)
    (freq : ∀ c, (bags A S c).card ≤ k) : Pack A S k := by
  classical
  induction k generalizing S with
  | zero =>
    have empty : S = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨c, hc⟩ := filled i hi
      have pos : 0 < (bags A S c).card := card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, hc⟩⟩
      exact pos.not_ge (freq c)
    subst S
    exact ⟨fun _ => 0, by simp, fun _ => .inr (by simp)⟩
  | succ k ih =>
    obtain ⟨T, sub, cov, good⟩ := minimal A S
    apply addBox good
    apply ih (fun i hi => filled i (mem_sdiff.mp hi).1)
    intro c
    have inc : bags A (S \ T) c ⊆ bags A S c := filter_subset_filter _ sdiff_subset
    by_cases seen : (bags A S c).Nonempty
    · obtain ⟨i, hi⟩ := cov c seen
      obtain ⟨a, b⟩ := mem_filter.mp hi
      have dec := card_lt_card ((ssubset_iff_of_subset inc).mpr
        ⟨i, mem_filter.mpr ⟨sub a, b⟩, fun u => (mem_sdiff.mp (mem_filter.mp u).1).2 a⟩)
      exact Nat.le_of_lt_succ (dec.trans_le (freq c))
    · rw [not_nonempty_iff_eq_empty.mp seen] at inc
      rw [subset_empty.mp inc, card_empty]
      exact Nat.zero_le _

private lemma upper (filled : ∀ i ∈ S, (A i).Nonempty)
    (size : 2 * S.card < (k + 1) * (k + 2)) : Pack A S k := by
  classical
  induction k generalizing S with
  | zero => exact sparse filled (fun c => (card_filter_le _ _).trans (by omega))
  | succ k ih =>
    by_cases small : ∀ c, (bags A S c).card ≤ k + 1
    · exact sparse filled small
    push Not at small
    obtain ⟨c, hc⟩ := small
    have good : Good A (bags A S c) := .inl ⟨c, fun _ h => (mem_filter.mp h).2⟩
    apply addBox good
    apply ih (fun i hi => filled i (mem_sdiff.mp hi).1)
    have := card_sdiff_add_card_eq_card (show bags A S c ⊆ S from filter_subset _ _)
    nlinarith

/-- Row i contains i + 1 bags, all of colour i. -/
private def row (i : ℕ) := (range (i + 1)).image (fun j => (i, j))

private def triangle : ℕ → Finset (ℕ × ℕ)
  | 0 => ∅
  | k + 1 => row k ∪ triangle k

private lemma below {x : ℕ × ℕ} (hx : x ∈ triangle k) : x.1 < k := by
  induction k with
  | zero => simp [triangle] at hx
  | succ k ih =>
    rcases mem_union.mp hx with hr | ht
    · obtain ⟨_, _, rfl⟩ := mem_image.mp hr
      exact Nat.lt_succ_self k
    · exact Nat.lt_succ_of_lt (ih ht)

private lemma size (k : ℕ) : 2 * (triangle k).card = k * (k + 1) := by
  induction k with
  | zero => simp [triangle]
  | succ k ih =>
    have dis : Disjoint (row k) (triangle k) := by
      apply disjoint_left.mpr
      intro x hx hy
      obtain ⟨_, _, rfl⟩ := mem_image.mp hx
      exact (Nat.lt_irrefl k) (below hy)
    have card : (row k).card = k + 1 := by
      unfold row
      rw [card_image_of_injOn (fun _ _ _ _ h => (Prod.mk.inj h).2), card_range]
    rw [triangle, card_union_of_disjoint dis, card]
    nlinarith

private def colours (x : ℕ × ℕ) : Finset ℕ := {x.1}

private lemma lower {U : Finset (ℕ × ℕ)} {f : ℕ × ℕ → ℕ}
    (valid : ∀ b, Good colours (U.filter (fun i => f i = b)))
    (sub : triangle k ⊆ U) (B : Finset ℕ) (used : ∀ x ∈ triangle k, f x ∈ B) :
    k ≤ B.card := by
  induction k generalizing B with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    by_contra! few
    have rows (j : ℕ) (hj : j ∈ range (k + 1)) : (k, j) ∈ triangle (k + 1) :=
      mem_union_left _ (mem_image.mpr ⟨j, hj, rfl⟩)
    have maps : Set.MapsTo (fun j => f (k, j)) ↑(range (k + 1)) ↑B :=
      fun j hj => used _ (rows j hj)
    obtain ⟨i, hi, j, hj, ne, e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
      (by simpa using few : B.card < (range (k + 1)).card) maps
    let b := f (k, i)
    let D := U.filter (fun x => f x = b)
    have u : (k, i) ∈ D := mem_filter.mpr ⟨sub (rows i hi), rfl⟩
    have v : (k, j) ∈ D := mem_filter.mpr ⟨sub (rows j hj), e.symm⟩
    have all (x : ℕ × ℕ) (hx : x ∈ D) : x.1 = k := by
      rcases valid b with ⟨c, same⟩ | privateColour
      · exact (mem_singleton.mp (same x hx)).symm.trans (mem_singleton.mp (same _ u))
      · obtain ⟨c, hc, only⟩ := privateColour _ u
        exact (ne (Prod.mk.inj (only _ v hc).symm).2).elim
    have old : triangle k ⊆ triangle (k + 1) := subset_union_right
    have less := ih (old.trans sub) (B.erase b) (by
      intro x hx
      refine mem_erase.mpr ⟨fun he => ?_, used x (old hx)⟩
      exact (below hx).ne (all x (mem_filter.mpr ⟨sub (old hx), he⟩)))
    have := card_erase_add_one (show b ∈ B from used _ (rows i hi))
    omega

public theorem threshold (n k : ℕ) : Enough n k ↔ 2 * n < (k + 1) * (k + 2) := by
  constructor
  · intro works
    by_contra! many
    have cells : 2 * (triangle (k + 1)).card = (k + 1) * (k + 2) := size (k + 1)
    have le : (triangle (k + 1)).card ≤ n := by rw [← cells] at many; omega
    obtain ⟨U, sub, card⟩ := Infinite.exists_superset_card_eq (triangle (k + 1)) n le
    obtain ⟨f, bound, good⟩ := works colours U card (fun i _ => singleton_nonempty _)
    have := lower good sub (range k) (fun i hi => mem_range.mpr (bound i (sub hi)))
    rw [card_range] at this
    omega
  · intro h α A S card filled
    exact upper filled (by omega)

public theorem solution : IsLeast {k | Enough 2012 k} 62 := by
  refine ⟨(threshold _ _).mpr (by decide), ?_⟩
  intro k hk
  have h := (threshold 2012 k).mp hk
  by_contra! small
  nlinarith

end Bariz.Turkey.JMO2012.P4
