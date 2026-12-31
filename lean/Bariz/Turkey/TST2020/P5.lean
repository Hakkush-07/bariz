module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.Nodup
import Mathlib.Data.Fintype.EquivFin
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.List.Perm.Basic

/-!
# Turkey Team Selection Test 2020, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2032822p14336311)

## Restatement

The students in a class have distinct names, and at least two of them
are friends. Some students are put on an ordered list, each at most
once. Starting with a blank blackboard, the students on the list take
turns in order. Each writes the names of all their friends whose names
are not yet on the board.

A list is called golden if everyone on it writes at least one name and,
by the end, the name of every student with at least one friend is on the
board. Prove that there is a golden list of even length.

## Solution

Start with the empty list. We keep its length even, and require every
student on it to write at least one new name belonging to someone on
the list.

Suppose a student $X$ has a friend $Y$ but has not been named yet. Put
$X$ at the beginning and $Y$ at the end of the list. Neither was on the
old list. Indeed $X$ has no friend on the list, and $Y$ would have
written $X$'s name.

Now $X$ writes $Y$'s name. Since $X$ writes no name from the old list,
each of its students can still write a new name belonging to that list.
Finally $Y$ writes $X$'s name. Thus we have extended the list by two
while preserving the required property.

This cannot go on indefinitely. When we stop, the list is golden.
$\square$
-/

namespace Bariz.Turkey.TST2020.P5

variable {V : Type} {F : V → V → Prop}

/-- Each writer adds a name in W that no earlier writer could have added.
The other names are unrestricted. -/
public inductive Writes (F : V → V → Prop) (W : Set V) : List V → Prop where
  | nil : Writes F W []
  | snoc {L : List V} {x y : V} (prev : Writes F W L) (allowed : y ∈ W)
      (friend : F x y) (newName : ∀ z ∈ L, ¬F z y) : Writes F W (L ++ [x])

@[expose] public def Covered (F : V → V → Prop) (L : List V) : Prop :=
  ∀ x, (∃ y, F x y) → ∃ z ∈ L, F z x

@[expose] public def Golden (F : V → V → Prop) (L : List V) : Prop :=
  L.Nodup ∧ Writes F Set.univ L ∧ Covered F L

variable {L : List V} {W : Set V} {x y : V}

private lemma Writes.distinct (h : Writes F W L) : L.Nodup := by
  induction h with
  | nil => simp
  | @snoc L x y _ _ xy fresh ih =>
    rw [List.nodup_append_comm]
    exact List.nodup_cons.mpr ⟨fun hx => fresh x hx xy, ih⟩

private lemma Writes.forget (h : Writes F W L) : Writes F Set.univ L := by
  induction h with
  | nil => exact .nil
  | snoc _ _ friend fresh ih => exact .snoc ih (Set.mem_univ _) friend fresh

/-- Prepending x keeps each old writer's witness available. -/
private lemma prepend (h : Writes F W L) (xy : F x y) (miss : ∀ z ∈ W, ¬F x z)
    {U : Set V} (sub : W ⊆ U) (hy : y ∈ U) : Writes F U (x :: L) := by
  induction h with
  | nil => exact Writes.snoc .nil hy xy (by simp)
  | @snoc L v w _ hw vw fresh ih =>
    rw [← List.cons_append]
    refine Writes.snoc ih (sub hw) vw ?_
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact miss _ hw
    · exact fresh z hz

private lemma extend (sym : ∀ {u v}, F u v → F v u) (irr : ∀ u, ¬F u u)
    (h : Writes F {z | z ∈ L} L) (xy : F x y) (miss : ¬∃ z ∈ L, F z x) :
    let M := x :: L ++ [y]
    Writes F {z | z ∈ M} M := by
  have first : Writes F {z | z ∈ x :: L ++ [y]} (x :: L) :=
    prepend h xy (fun z hz xz => miss ⟨z, hz, sym xz⟩)
      (by intro z hz; simp only [Set.mem_ofPred_eq] at *; simp [hz]) (by simp)
  refine Writes.snoc first (by simp) (sym xy) ?_
  intro z hz
  rcases List.mem_cons.mp hz with rfl | hz
  · exact irr _
  · exact fun zx => miss ⟨z, hz, zx⟩

private lemma build [Finite V] {L : List V} (sym : ∀ {u v}, F u v → F v u) (irr : ∀ u, ¬ F u u)
    (h : Writes F {z | z ∈ L} L) (even : L.length % 2 = 0) :
    ∃ M, Golden F M ∧ M.length % 2 = 0 := by
  by_cases done : Covered F L
  · exact ⟨L, ⟨h.distinct, h.forget, done⟩, even⟩
  unfold Covered at done
  push Not at done
  obtain ⟨x, ⟨y, xy⟩, miss⟩ := done
  have next := extend (F := F) sym irr h xy (by simpa using miss)
  apply build sym irr next
  simp only [List.length_cons, List.length_append, List.length_nil]
  omega
termination_by Nat.card V - L.length
decreasing_by
  let _ := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card]
  have := next.distinct.length_le_card
  simp only [List.length_cons, List.length_append, List.length_nil] at this ⊢
  omega

public theorem solution [Finite V] (sym : ∀ {u v}, F u v → F v u) (irr : ∀ u, ¬ F u u)
    (_friends : ∃ u v, F u v) : ∃ L, Golden F L ∧ L.length % 2 = 0 :=
  build (F := F) (L := []) sym irr .nil rfl

end Bariz.Turkey.TST2020.P5
