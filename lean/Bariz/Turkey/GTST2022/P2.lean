module

public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Bounds.Defs
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Turkey EGMO Team Selection Test 2022, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2802960p24699172)

## Restatement

Let $n\ge29$. We are given a family of three-element subsets of
$\{1,\ldots,n\}$, any two distinct members having at most one common
element. A set is called nice if it contains no member of the family.
Find the least $n$ for which, no matter how the family is chosen, every
nice set of size $29$ can be enlarged by one element while remaining nice.

## Solution

**Answer.** $29+\binom{29}{2}+1=436$.

We take $n\ge29$ so that a set of the required size can exist. More
generally, let $A$ be a nice set of size $r$. If we cannot add an element
$x$ outside $A$, there must be a forbidden triple consisting of $x$ and
a pair from $A$. Choose one such pair for each $x$ that we cannot add.
No pair can be chosen twice, since two different triples would then have
two elements in common. Thus at most $\binom r2$ elements are blocked.

Conversely, suppose $r\le n\le r+\binom r2$. Fix any $r$-element set
$A$ and assign a different pair from $A$ to each element outside $A$.
Take as forbidden triples each outside element together with its assigned
pair. Two such triples meet in at most one element. Now $A$ is nice,
but no element can be added. $\square$
-/

namespace Bariz.Turkey.GTST2022.P2

open Finset

variable {n r : ℕ}

@[expose] public def Nice (H : Finset (Finset (Fin n))) (A : Finset (Fin n)) : Prop :=
  ∀ T ∈ H, ¬ T ⊆ A

@[expose] public def Extends (r n : ℕ) : Prop :=
  ∀ H : Finset (Finset (Fin n)), (∀ T ∈ H, T.card = 3) →
    (∀ T ∈ H, ∀ U ∈ H, T ≠ U → (T ∩ U).card ≤ 1) →
    ∀ A : Finset (Fin n), A.card = r → Nice H A → ∃ x ∉ A, Nice H (insert x A)

private lemma enough (big : r + r.choose 2 < n) : Extends r n := by
  intro H size meet A card nice
  by_contra bad
  have blocked (x : ↥(Aᶜ)) : ∃ P : ↥(A.powersetCard 2), insert x.val P.val ∈ H := by
    have h : ¬ Nice H (insert x.val A) := fun good => bad ⟨_, mem_compl.mp x.property, good⟩
    unfold Nice at h
    push Not at h
    obtain ⟨T, ht, sub⟩ := h
    have tx : x.val ∈ T := by
      by_contra he
      exact nice T ht (fun y hy =>
        (mem_insert.mp (sub hy)).resolve_left (fun e => he (e ▸ hy)))
    have s : T.erase x.val ⊆ A := fun _ hy =>
      (mem_insert.mp (sub (mem_erase.mp hy).2)).resolve_left (mem_erase.mp hy).1
    refine ⟨⟨T.erase x.val, mem_powersetCard.mpr ⟨s, ?_⟩⟩, ?_⟩
    · rw [card_erase_of_mem tx, size _ ht]
    · simpa only [insert_erase tx] using ht
  choose f hf using blocked
  have inj : Function.Injective f := by
    intro x y eq
    apply Subtype.ext
    by_contra ne
    have diff : insert x.val (f x).val ≠ insert y.val (f y).val := by
      intro same
      have mem : x.val ∈ insert y.val (f y).val := same ▸ mem_insert_self ..
      exact mem_compl.mp x.property
        ((mem_powersetCard.mp (f y).property).1 ((mem_insert.mp mem).resolve_left ne))
    have sub : (f x).val ⊆ insert x.val (f x).val ∩ insert y.val (f y).val :=
      subset_inter (subset_insert ..) (by rw [eq]; exact subset_insert ..)
    have le := (card_le_card sub).trans (meet _ (hf x) _ (hf y) diff)
    rw [(mem_powersetCard.mp (f x).property).2] at le
    omega
  have le := Fintype.card_le_of_injective f inj
  rw [Fintype.card_coe, Fintype.card_coe, card_compl, Fintype.card_fin, card_powersetCard,
    card] at le
  omega

private lemma example_family (hr : r ≤ n) (small : n ≤ r + r.choose 2) : ¬Extends r n := by
  obtain ⟨A, _, size⟩ := exists_subset_card_eq
    (show r ≤ (univ : Finset (Fin n)).card by simpa using hr)
  have le : Fintype.card ↥(Aᶜ) ≤ Fintype.card ↥(A.powersetCard 2) := by
    rw [Fintype.card_coe, Fintype.card_coe, card_compl, Fintype.card_fin,
      card_powersetCard, size]
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le le
  let T (x : ↥(Aᶜ)) := insert x.val (f x).val
  let H := univ.image T
  have sub (x) : (f x).val ⊆ A := (mem_powersetCard.mp (f x).property).1
  have pair (x) : (f x).val.card = 2 := (mem_powersetCard.mp (f x).property).2
  have outside (x y : ↥(Aᶜ)) : x.val ∉ (f y).val := fun h => mem_compl.mp x.property (sub y h)
  have triple : ∀ t ∈ H, t.card = 3 := by
    intro t ht
    obtain ⟨x, _, rfl⟩ := mem_image.mp ht
    unfold T
    rw [card_insert_of_notMem (outside x x), pair]
  have meet : ∀ t ∈ H, ∀ u ∈ H, t ≠ u → (t ∩ u).card ≤ 1 := by
    intro t ht u hu ne
    obtain ⟨x, _, rfl⟩ := mem_image.mp ht
    obtain ⟨y, _, rfl⟩ := mem_image.mp hu
    have xy : x.val ≠ y.val := fun e => ne (congrArg T (Subtype.ext e))
    have inter : T x ∩ T y ⊆ (f x).val ∩ (f y).val := by
      intro z hz
      obtain ⟨hx, hy⟩ := mem_inter.mp hz
      rcases mem_insert.mp hx with rfl | ax
      · exact (outside x y ((mem_insert.mp hy).resolve_left xy)).elim
      rcases mem_insert.mp hy with rfl | ay
      · exact (outside y x ax).elim
      exact mem_inter.mpr ⟨ax, ay⟩
    by_contra! many
    have a := eq_of_subset_of_card_le (inter.trans inter_subset_left) (by rw [pair]; omega)
    have b := eq_of_subset_of_card_le (inter.trans inter_subset_right) (by rw [pair]; omega)
    exact ne (congrArg T (f.injective (Subtype.ext (a.symm.trans b))))
  have nice : Nice H A := by
    intro t ht incl
    obtain ⟨x, _, rfl⟩ := mem_image.mp ht
    exact mem_compl.mp x.property (incl (mem_insert_self ..))
  intro good
  obtain ⟨x, hx, next⟩ := good H triple meet A size nice
  let y : ↥(Aᶜ) := ⟨x, mem_compl.mpr hx⟩
  exact next (T y) (mem_image_of_mem _ (mem_univ _)) (insert_subset_insert _ (sub y))

public theorem threshold (r : ℕ) :
    IsLeast {n | r ≤ n ∧ Extends r n} (r + r.choose 2 + 1) := by
  refine ⟨⟨by omega, enough (by omega)⟩, ?_⟩
  rintro n ⟨hr, good⟩
  by_contra! small
  exact example_family hr (by omega) good

public theorem solution : IsLeast {n | 29 ≤ n ∧ Extends 29 n} 436 :=
  threshold 29

end Bariz.Turkey.GTST2022.P2
