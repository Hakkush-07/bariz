module

public import Mathlib.Data.Set.Card
public import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Max
import Mathlib.Order.Preorder.Finite

/-!
# Turkey Team Selection Test 1998, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h449148p2527906)

## Restatement

Let $A=\{1,2,3,4,5\}$. How many functions $f$ from the nonempty subsets
of $A$ to $A$ satisfy $f(B)\in B$ and
$$f(B\cup C)\in\{f(B),f(C)\}$$
for all nonempty $B,C\subseteq A$?

## Solution

If $B\subseteq C$ and $f(C)\in B$, then $f(B)=f(C)$. Indeed, for a
proper inclusion write $C=B\cup(C\setminus B)$ and note that the second
set cannot contribute $f(C)$.

Now choose $f(A)$ first, remove it, choose from the remaining set, and
continue until all five elements have been ordered. Every nonempty $B$
must select its first element in this order. At the step when this element
is chosen, the remaining set still contains all of $B$, so the observation
above applies. Conversely, choosing the first element in any fixed order
satisfies both requirements. The order is recovered by the same removal
procedure. Hence there are $5!=120$ functions. $\square$

## Formalization

We label the elements by $0,\ldots,n-1$. Each element is ranked by the
number of elements that can be selected in its presence, excluding itself.
-/

namespace Bariz.Turkey.TST1998.P3

open Finset

public abbrev Choice (n : ℕ) := (s : Finset (Fin n)) → s.Nonempty → Fin n

variable {n : ℕ}

@[expose] public def Good (f : Choice n) : Prop :=
  (∀ s hs, f s hs ∈ s) ∧ ∀ s t hs ht,
    f (s ∪ t) hs.inl = f s hs ∨ f (s ∪ t) hs.inl = f t ht

private lemma contract {f : Choice n} (hf : Good f) {s t : Finset (Fin n)}
    {hs : s.Nonempty} {ht : t.Nonempty} (sub : s ⊆ t) (h : f t ht ∈ s) :
    f t ht = f s hs := by
  by_cases e : t ⊆ s
  · obtain rfl := Subset.antisymm sub e
    rfl
  have hd := sdiff_nonempty.mpr e
  have eq : f (s ∪ t \ s) hs.inl = f t ht := by
    congr 1
    exact union_sdiff_of_subset sub
  rcases hf.2 s (t \ s) hs hd with a | a
  · exact eq.symm.trans a
  · exact ((mem_sdiff.mp (hf.1 _ hd)).2 ((eq.symm.trans a) ▸ h)).elim

private def Before (f : Choice n) (x y : Fin n) : Prop :=
  ∃ s hs, f s hs = x ∧ y ∈ s

private lemma trans {f : Choice n} (hf : Good f) {x y z : Fin n}
    (a : Before f x y) (b : Before f y z) : Before f x z := by
  obtain ⟨s, hs, rfl, hys⟩ := a
  obtain ⟨t, ht, rfl, hzt⟩ := b
  refine ⟨s ∪ t, hs.inl, ?_, mem_union_right _ hzt⟩
  rcases hf.2 s t hs ht with e | e
  · exact e
  exact contract hf subset_union_left (e ▸ hys)

private lemma antisymm {f : Choice n} (hf : Good f) {x y : Fin n}
    (a : Before f x y) (b : Before f y x) : x = y := by
  obtain ⟨s, hs, rfl, hys⟩ := a
  obtain ⟨t, ht, rfl, hxt⟩ := b
  rcases hf.2 s t hs ht with e | e
  · exact e.symm.trans (contract hf subset_union_right (e ▸ hxt))
  exact (contract hf subset_union_left (e ▸ hys)).symm.trans e

open scoped Classical in
private lemma order {f : Choice n} (hf : Good f) :
    ∃ p : Equiv.Perm (Fin n), ∀ s hs, ∀ y ∈ s, p (f s hs) ≤ p y := by
  let above (y : Fin n) := univ.filter fun x => Before f x y ∧ x ≠ y
  have mem (x y) : x ∈ above y ↔ Before f x y ∧ x ≠ y := by simp [above]
  have no (x) : x ∉ above x := by simp [mem]
  have bound (x) : #(above x) < n := by
    have ss : above x ⊂ univ :=
      (ssubset_iff_of_subset (subset_univ _)).mpr ⟨x, mem_univ x, no x⟩
    simpa using card_lt_card ss
  let rank (x) : Fin n := ⟨_, bound x⟩
  have lt {x y} (a : Before f x y) (ne : x ≠ y) : rank x < rank y := by
    have sub : above x ⊆ above y := by
      intro z hz
      obtain ⟨b, e⟩ := (mem z x).mp hz
      refine (mem z y).mpr ⟨trans hf b a, ?_⟩
      rintro rfl
      exact e (antisymm hf b a)
    exact card_lt_card ((ssubset_iff_of_subset sub).mpr
      ⟨x, (mem x y).mpr ⟨a, ne⟩, no x⟩)
  have inj : Function.Injective rank := by
    intro x y e
    by_contra ne
    have hs : ({x, y} : Finset (Fin n)).Nonempty := by simp
    rcases mem_insert.mp (hf.1 _ hs) with a | a
    · exact (lt ⟨_, hs, a, by simp⟩ ne).ne e
    exact (lt ⟨_, hs, mem_singleton.mp a, by simp⟩ (Ne.symm ne)).ne e.symm
  refine ⟨Equiv.ofBijective rank (Finite.injective_iff_bijective.mp inj), ?_⟩
  intro s hs y hy
  by_cases e : f s hs = y
  · rw [e]
  exact (lt ⟨s, hs, rfl, hy⟩ e).le

private noncomputable def first (p : Equiv.Perm (Fin n)) : Choice n :=
  fun s hs => (s.exists_min_image p hs).choose

private lemma least (p : Equiv.Perm (Fin n)) (s : Finset (Fin n)) (hs : s.Nonempty) :
    first p s hs ∈ s ∧ ∀ x ∈ s, p (first p s hs) ≤ p x :=
  (s.exists_min_image p hs).choose_spec

private lemma good_first (p : Equiv.Perm (Fin n)) : Good (first p) := by
  refine ⟨fun s hs => (least p s hs).1, ?_⟩
  intro s t hs ht
  obtain ⟨mem, le⟩ := least p (s ∪ t) hs.inl
  rcases mem_union.mp mem with h | h
  · exact Or.inl (p.injective (le_antisymm (le _ (mem_union_left _ (least p s hs).1))
      ((least p s hs).2 _ h)))
  exact Or.inr (p.injective (le_antisymm (le _ (mem_union_right _ (least p t ht).1))
    ((least p t ht).2 _ h)))

private lemma inj : Function.Injective (first (n := n)) := by
  intro p q eq
  have mono : StrictMono (q ∘ p.symm) := by
    intro i j h
    let s := ({p.symm i, p.symm j} : Finset (Fin n))
    have hs : s.Nonempty := by simp [s]
    have e : first p s hs = p.symm i := by
      rcases mem_insert.mp (least p s hs).1 with e | e
      · exact e
      have bad := (least p s hs).2 (p.symm i) (by simp [s])
      rw [mem_singleton.mp e, p.apply_symm_apply, p.apply_symm_apply] at bad
      exact (h.not_ge bad).elim
    rw [eq] at e
    have le := (least q s hs).2 (p.symm j) (by simp [s])
    rw [e] at le
    exact le.lt_of_ne (fun e => h.ne (p.symm.injective (q.injective e)))
  apply Equiv.ext
  intro x
  simpa only [Function.comp_apply, p.symm_apply_apply] using
    (mono.apply_eq (x := p x)).symm

public theorem count (n : ℕ) : {f : Choice n | Good f}.ncard = n.factorial := by
  have eq : {f : Choice n | Good f} = Set.range first := by
    ext f
    constructor
    · intro hf
      obtain ⟨p, hp⟩ := order hf
      refine ⟨p, ?_⟩
      funext s hs
      exact p.injective (le_antisymm ((least p s hs).2 _ (hf.1 s hs))
        (hp s hs _ (least p s hs).1))
    · rintro ⟨p, rfl⟩
      exact good_first p
  rw [eq, Set.ncard_range_of_injective inj, Nat.card_eq_fintype_card,
    Fintype.card_perm, Fintype.card_fin]

public theorem solution : {f : Choice 5 | Good f}.ncard = 120 := count 5

end Bariz.Turkey.TST1998.P3
