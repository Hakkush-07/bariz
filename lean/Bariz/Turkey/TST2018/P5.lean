module

public import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Max

/-!
# Turkey Team Selection Test 2018, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1615478p10098511)

## Restatement

In a school, a group of $25$ students is called a team if any two of its members
are friends. Every student belongs to at least one team. If any two friends end their
friendship, at least one student is left without a team.

A team is special if one of its members has no friends outside it. Prove that any
two friends belong to a common special team.

## Solution

Write $\mathcal T(x)$ for the family of teams containing $x$. For any two friends
$a,b$ there is a student $x$ such that every team in $\mathcal T(x)$ contains
both $a$ and $b$. Indeed, take a student left without a team when $a$ and $b$
end their friendship.

Fix $a,b$ and choose such an $x$ with $|\mathcal T(x)|$ as small as possible.
Take any friend $y$ of $x$. Applying the same observation to $x,y$, we find a student
$z$ whose every team contains $x$ and $y$. Thus $\mathcal T(z)\subseteq\mathcal T(x)$.
In particular, every team of $z$ also contains $a,b$, so minimality gives
$\mathcal T(z)=\mathcal T(x)$.

It follows that every friend of $x$ belongs to every team of $x$. Any one of
these teams is special and contains $a,b$. $\square$
-/

namespace Bariz.Turkey.TST2018.P5

open Finset

variable {V : Type} [Fintype V] (F : V → V → Prop)

@[expose] public def Team (S : Finset V) : Prop :=
  S.card = 25 ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → F u v

@[expose] public def Ends (a b u v : V) : Prop :=
  F u v ∧ ¬ (u = a ∧ v = b ∨ u = b ∧ v = a)

private noncomputable def teams (x : V) : Finset (Finset V) := by
  classical
  exact univ.filter fun S => x ∈ S ∧ Team F S

private lemma mem_teams {x : V} {S : Finset V} :
    S ∈ teams F x ↔ x ∈ S ∧ Team F S := by
  classical
  simp [teams]

omit [Fintype V] in
public theorem solution [Finite V]
    (cover : ∀ x, ∃ S, x ∈ S ∧ Team F S)
    (critical : ∀ u v, F u v → ∃ x, ∀ S, x ∈ S → ¬ Team (Ends F u v) S)
    (a b : V) (hab : F a b) :
    ∃ S, Team F S ∧ a ∈ S ∧ b ∈ S ∧ ∃ x ∈ S, ∀ y, F x y → y ∈ S := by
  classical
  let := Fintype.ofFinite V
  let W (u v x : V) := ∀ S ∈ teams F x, u ∈ S ∧ v ∈ S
  have witness (u v : V) (h : F u v) : ∃ x, W u v x := by
    obtain ⟨x, hx⟩ := critical u v h
    refine ⟨x, ?_⟩
    intro S hS
    obtain ⟨hs, hc, hp⟩ := (mem_teams F).mp hS
    by_contra hn
    apply hx S hs
    refine ⟨hc, fun i hi j hj hij => ⟨hp i hi j hj hij, ?_⟩⟩
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hn ⟨hi, hj⟩
    · exact hn ⟨hj, hi⟩
  obtain ⟨w, hw⟩ := witness a b hab
  obtain ⟨x, hx, hmin⟩ := (univ.filter (W a b)).exists_min_image
    (fun x => (teams F x).card) ⟨w, mem_filter.mpr ⟨mem_univ _, hw⟩⟩
  obtain ⟨S, hs, ht⟩ := cover x
  have hS := (mem_teams F).mpr ⟨hs, ht⟩
  have h := (mem_filter.mp hx).2
  refine ⟨S, ht, (h S hS).1, (h S hS).2, x, hs, ?_⟩
  intro y hy
  obtain ⟨z, hz⟩ := witness x y hy
  have sub : teams F z ⊆ teams F x := by
    intro T hT
    exact (mem_teams F).mpr ⟨(hz T hT).1, ((mem_teams F).mp hT).2⟩
  have hz' : W a b z := fun T hT => h T (sub hT)
  have eq := eq_of_subset_of_card_le sub (hmin z (mem_filter.mpr ⟨mem_univ _, hz'⟩))
  exact (hz S (eq.symm ▸ hS)).2

end Bariz.Turkey.TST2018.P5
