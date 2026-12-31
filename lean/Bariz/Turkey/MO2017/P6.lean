module

public import Mathlib.Logic.Relation
public import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Max
import Mathlib.Logic.Equiv.Basic

/-!
# Turkey Mathematical Olympiad 2017, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1582501p9773175)

## Restatement

A finite number of vertical sticks are fixed to a board. Each carries a bead that can be
set at any integer height from $1$ to $2017$. Some pairs of beads are joined by elastic
bands. A young ant can travel between any two beads along the bands. An old ant can
use a band only if the heights at its ends differ by at most one.

A placement is valid if beads joined by a band have different heights. Given that
a valid placement exists, prove that there is a valid placement in which the old ant
can travel between any two beads.

## Solution

Fix a starting bead. Among all valid placements, choose one in which the old ant
can reach as many beads as possible. Let $S$ be the set of these beads.

If some bead is outside $S$, there is a band from $a\in S$ to $b\notin S$.
Keep the heights in $S$ fixed and choose a valid placement minimizing the height
difference across this band. All beads in $S$ are still reachable. By maximality,
no band leaving $S$ can have height difference one.

Now interchange two heights **outside** $S$ only, namely the height of $b$ and
the next height towards that of $a$. Outside $S$ this just permutes the heights,
and across the boundary each difference was at least two and changes by at most
one. So the placement is valid, yet the difference on $ab$ has decreased.
This contradiction finishes the proof. $\square$

## Formalization

The heights are numbered from zero. The same argument works with any finite
number of available heights.
-/

namespace Bariz.Turkey.MO2017.P6

open Finset Relation

variable {V : Type} {k : ℕ} (E : V → V → Prop)

@[expose] public def Valid (f : V → Fin k) : Prop :=
  ∀ x y, E x y → f x ≠ f y

@[expose] public def gap (i j : Fin k) : ℕ :=
  (i.val - j.val) + (j.val - i.val)

@[expose] public def Walk (f : V → Fin k) (x y : V) : Prop :=
  E x y ∧ gap (f x) (f y) ≤ 1

private lemma closer (i j : Fin k) (hne : i ≠ j) :
    ∃ t, gap j t ≤ 1 ∧ gap i t < gap i j := by
  by_cases h : i.val < j.val
  · refine ⟨⟨j.val - 1, by omega⟩, ?_⟩
    simp only [gap]
    omega
  · refine ⟨⟨j.val + 1, by omega⟩, ?_⟩
    simp only [gap]
    omega

private lemma motion (i j x : Fin k) (h : gap i j ≤ 1) :
    gap (Equiv.swap i j x) x ≤ 1 := by
  rw [Equiv.swap_apply_def]
  unfold gap at *
  split_ifs <;> omega

variable [Fintype V]

private noncomputable def region (o : V) (f : V → Fin k) : Finset V := by
  classical
  exact univ.filter (ReflTransGen (Walk E f) o)

private lemma mem_region {o x : V} {f : V → Fin k} :
    x ∈ region E o f ↔ ReflTransGen (Walk E f) o x := by
  classical
  simp [region]

private lemma preserve {o : V} {f g : V → Fin k}
    (agree : ∀ x ∈ region E o f, g x = f x) : region E o f ⊆ region E o g := by
  intro x hx
  rw [mem_region] at hx ⊢
  induction hx with
  | refl => exact .refl
  | @tail u v path step ih =>
    refine ih.tail ⟨step.1, ?_⟩
    rw [agree u ((mem_region E).mpr path), agree v ((mem_region E).mpr (path.tail step))]
    exact step.2

private lemma improve (sym : ∀ x y, E x y → E y x)
    {o : V} {f : V → Fin k} (valid : Valid E f)
    (best : ∀ g : V → Fin k, Valid E g → (region E o g).card ≤ (region E o f).card)
    {a b : V} (ha : a ∈ region E o f) (edge : E a b) : b ∈ region E o f := by
  classical
  let S := region E o f
  let ok (g : V → Fin k) := Valid E g ∧ ∀ x ∈ S, g x = f x
  let D (g : V → Fin k) := gap (g a) (g b)
  obtain ⟨g, hg, least⟩ := (univ.filter ok).exists_min_image D
    ⟨f, mem_filter.mpr ⟨mem_univ _, valid, fun _ _ => rfl⟩⟩
  obtain ⟨vg, ag⟩ := (mem_filter.mp hg).2
  have same : S = region E o g := eq_of_subset_of_card_le (preserve E ag) (best g vg)
  have cross (x y : V) (hx : x ∈ S) (hy : y ∉ S) (h : E x y) : 1 < gap (g x) (g y) := by
    apply lt_of_not_ge
    intro h1
    rw [same, mem_region] at hx hy
    exact hy (hx.tail ⟨h, h1⟩)
  by_contra hb
  obtain ⟨t, ht, drop⟩ := closer _ _ (vg a b edge)
  let p := Equiv.swap (g b) t
  let q (x : V) := if x ∈ S then g x else p (g x)
  have safe (x y : V) (hx : x ∈ S) (hy : y ∉ S) (h : E x y) : g x ≠ p (g y) := by
    intro he
    have h1 := cross x y hx hy h
    rw [he] at h1
    exact h1.not_ge (motion _ _ _ ht)
  have vq : Valid E q := by
    intro x y h
    unfold q
    split_ifs with hx hy hy
    · exact vg x y h
    · exact safe x y hx hy h
    · exact (safe y x hy hx (sym x y h)).symm
    · exact p.injective.ne (vg x y h)
  have aq : ∀ x ∈ S, q x = f x := fun x hx => by simp [q, hx, ag x hx]
  have bound := least q (mem_filter.mpr ⟨mem_univ _, vq, aq⟩)
  have ha' : a ∈ S := ha
  have hb' : b ∉ S := hb
  simp only [D, q, ite_eq_left ha', ite_eq_right hb', p, Equiv.swap_apply_left] at bound
  exact drop.not_ge bound

omit [Fintype V] in
public theorem solution [Finite V] (sym : ∀ x y, E x y → E y x)
    (connected : ∀ x y, ReflTransGen E x y) (initial : V → Fin k) (hi : Valid E initial) :
    ∃ f : V → Fin k, Valid E f ∧ ∀ x y, ReflTransGen (Walk E f) x y := by
  classical
  let := Fintype.ofFinite V
  by_cases h : Nonempty V
  · obtain ⟨o⟩ := h
    obtain ⟨f, hf, best⟩ := (univ.filter (Valid E (k := k))).exists_max_image
      (fun f => (region E o f).card) ⟨initial, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
    have vf := (mem_filter.mp hf).2
    have reach (x : V) : ReflTransGen (Walk E f) o x := by
      rw [← mem_region]
      induction connected o x with
      | refl => exact (mem_region E).mpr .refl
      | tail _ edge ih =>
        exact improve E sym vf (fun g vg => best g (mem_filter.mpr ⟨mem_univ _, vg⟩)) ih edge
    have rev (x : V) : ReflTransGen (Walk E f) x o := by
      induction reach x with
      | refl => exact .refl
      | tail _ step ih =>
        exact ih.head ⟨sym _ _ step.1, by simpa only [gap, Nat.add_comm] using step.2⟩
    exact ⟨f, vf, fun x y => (rev x).trans (reach y)⟩
  · exact ⟨initial, hi, fun x => (h ⟨x⟩).elim⟩

end Bariz.Turkey.MO2017.P6
