module

public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Bounds.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat

/-!
# Turkey Mathematical Olympiad 2010, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h382472p2119608)

## Restatement

Let $K$ consist of all sides and diagonals of a convex $2010$-gon. A subset
of $K$ is intersecting if every two of its segments meet, possibly at an
endpoint. Find the largest possible size of the union of two intersecting sets.

## Solution

**Answer.** $4019$.

Number the vertices $0,\ldots,2009$ in order. Write each segment as $(i,j)$
with $i<j$. Two segments meet precisely when
$i\le i'\le j\le j'$ or $i'\le i\le j'\le j$.

In an intersecting family, order the segments by $i+j$. Both coordinates
are nondecreasing, so no sum occurs twice. Let $p$ be the largest first
coordinate. Every second coordinate is at least $p$. Hence all sums lie
between $p$ and $p+2009$, giving at most $2010$ segments.

If there are $2010$, all sums occur and each coordinate increases by at most
one at each step. Consider two such families with parameters $p\le q$.
At sum $q$ the second family has first coordinate zero. At sum $p+2009$
the first family has first coordinate $p$ and the second has first coordinate
at least $p$. Thus the first coordinates must agree at some common sum,
and the two families share a segment.

For equality take all segments through vertex $1$ together with $(0,2)$,
and all segments through vertex $4$ together with $(3,5)$. Each family is
intersecting and only $(1,4)$ occurs in both. $\square$
-/

namespace Bariz.Turkey.MO2010.P6

open Finset

public abbrev Chord := ℕ × ℕ

@[expose] public def Meets (u v : Chord) :=
  (u.1 ≤ v.1 ∧ v.1 ≤ u.2 ∧ u.2 ≤ v.2) ∨ (v.1 ≤ u.1 ∧ u.1 ≤ v.2 ∧ v.2 ≤ u.2)

@[expose] public def Family (S : Finset Chord) :=
  (∀ u ∈ S, u.1 < u.2 ∧ u.2 ≤ 2009) ∧ ∀ u ∈ S, ∀ v ∈ S, Meets u v

private def rank (u : Chord) := u.1 + u.2
private def peak (S : Finset Chord) := S.sup Prod.fst

variable {S T : Finset Chord}

private lemma span (h : Family S) :
    (S.image rank).card = S.card ∧ S.image rank ⊆ Icc (peak S) (peak S + 2009) := by
  constructor
  · refine card_image_of_injOn ?_
    intro x hx y hy eq
    have m := h.2 x hx y hy
    unfold rank at eq
    unfold Meets at m
    apply Prod.ext <;> omega
  · apply image_subset_iff.mpr
    intro x hx
    have lo : peak S ≤ x.2 := by
      apply Finset.sup_le
      intro y hy
      have m := h.2 x hx y hy
      have := h.1 x hx
      unfold Meets at m
      omega
    exact mem_Icc.mpr ⟨lo.trans (Nat.le_add_left _ _),
      Nat.add_le_add (le_sup (f := Prod.fst) hx) (h.1 x hx).2⟩

private lemma bound (h : Family S) : S.card ≤ 2010 := by
  have := card_le_card (span h).2
  rw [(span h).1, Nat.card_Icc] at this
  omega

private lemma full (h : Family S) (size : S.card = 2010) (i : ℕ)
    (lo : peak S ≤ i) (hi : i ≤ peak S + 2009) : ∃ u ∈ S, u.1 + u.2 = i := by
  have eq := eq_of_subset_of_card_le (span h).2 (by rw [(span h).1, size, Nat.card_Icc]; omega)
  exact mem_image.mp (eq.symm ▸ mem_Icc.mpr ⟨lo, hi⟩ : i ∈ S.image rank)

private lemma cross (h : Family S) (g : Family T) (s : S.card = 2010)
    (t : T.card = 2010) (le : peak S ≤ peak T) : (S ∩ T).Nonempty := by
  by_contra no
  have pq : peak T ≤ 2009 := Finset.sup_le fun x hx => (g.1 x hx).1.le.trans (g.1 x hx).2
  have diff (u) (hu : u ∈ S) (v) (hv : v ∈ T) : u ≠ v := by
    rintro rfl
    exact no ⟨u, mem_inter.mpr ⟨hu, hv⟩⟩
  have ahead (i : ℕ) (lo : peak T ≤ i) (hi : i ≤ peak S + 2009)
      (u) (hu : u ∈ S) (ru : u.1 + u.2 = i) (v) (hv : v ∈ T) (rv : v.1 + v.2 = i) :
      v.1 < u.1 := by
    have ne : u.1 ≠ v.1 := fun e => diff u hu v hv (Prod.ext e (by omega))
    induction i, lo using Nat.le_induction generalizing u v with
    | base =>
      have low : peak T ≤ v.2 := by
        apply Finset.sup_le
        intro w hw
        have m := g.2 v hv w hw
        have := g.1 v hv
        unfold Meets at m
        omega
      omega
    | succ i lo ih =>
      obtain ⟨a, ha, ra⟩ := full h s i (by omega) (by omega)
      obtain ⟨b, hb, rb⟩ := full g t i lo (by omega)
      have old := ih (by omega) a ha ra b hb rb (fun e => diff a ha b hb (Prod.ext e (by omega)))
      have ma := h.2 a ha u hu
      have mb := g.2 b hb v hv
      unfold Meets at ma mb
      omega
  obtain ⟨u, hu, ru⟩ := full h s (peak S + 2009) (by omega) le_rfl
  obtain ⟨v, hv, rv⟩ := full g t (peak S + 2009) (by omega) (by omega)
  have hu' : u.1 ≤ peak S := le_sup (f := Prod.fst) hu
  have := ahead (peak S + 2009) (by omega) le_rfl u hu ru v hv rv
  have := g.1 v hv
  omega

private def ray (p i : ℕ) : Chord :=
  if i < p then (i, p) else if i = p then (p - 1, p + 1) else (p, i)

private def fan (p : ℕ) := (range 2010).image (ray p)

private lemma fan_ok {p : ℕ} (a : 1 ≤ p) (b : p < 2009) :
    Family (fan p) ∧ (fan p).card = 2010 := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    rw [mem_range] at hi
    unfold ray
    split_ifs <;> dsimp <;> omega
  · intro x hx y hy
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hy
    unfold ray
    split_ifs <;> simp only [Meets] <;> omega
  · unfold fan
    rw [card_image_of_injOn, card_range]
    intro i _ j _ e
    unfold ray at e
    split_ifs at e <;> simp only [Prod.mk.injEq] at e <;> omega

private lemma common : fan 1 ∩ fan 4 = {(1, 4)} := by
  ext x
  constructor
  · intro hx
    obtain ⟨ha, hb⟩ := mem_inter.mp hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp ha
    obtain ⟨j, _, he⟩ := mem_image.mp hb
    rw [mem_singleton]
    apply Prod.ext <;> unfold ray at he ⊢ <;> split_ifs at he ⊢ <;>
      simp only [Prod.mk.injEq] at he ⊢ <;> omega
  · intro hx
    rw [mem_singleton] at hx
    subst x
    exact mem_inter.mpr ⟨mem_image.mpr ⟨4, mem_range.mpr (by decide), rfl⟩,
      mem_image.mpr ⟨1, mem_range.mpr (by decide), rfl⟩⟩

private lemma add_sizes {A B : Finset Chord} (a : A.card = 2010) (b : B.card = 2010)
    (eq : A ∩ B = {(1, 4)}) : (A ∪ B).card = 4019 := by
  have h := card_union_add_card_inter A B
  rw [eq, card_singleton, a, b] at h
  omega

public theorem solution :
    IsGreatest {k | ∃ S T, Family S ∧ Family T ∧ (S ∪ T).card = k} 4019 := by
  constructor
  · obtain ⟨a, sa⟩ := fan_ok (p := 1) (by decide) (by decide)
    obtain ⟨b, sb⟩ := fan_ok (p := 4) (by decide) (by decide)
    exact ⟨_, _, a, b, add_sizes sa sb common⟩
  · rintro _ ⟨S, T, h, g, rfl⟩
    have := bound h
    have := bound g
    have := card_union_add_card_inter S T
    by_contra! big
    have s : S.card = 2010 := by omega
    have t : T.card = 2010 := by omega
    rcases le_total (peak S) (peak T) with p | p
    · have := card_pos.mpr (cross h g s t p)
      omega
    · have := card_pos.mpr (cross g h t s p)
      rw [inter_comm] at this
      omega

end Bariz.Turkey.MO2010.P6
