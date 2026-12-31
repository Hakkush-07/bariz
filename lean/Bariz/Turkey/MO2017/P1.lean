module

public import Mathlib.Data.Set.Basic

/-!
# Turkey Mathematical Olympiad 2017, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1581076p9756889)

## Restatement

A town has $2017$ residents and $25$ dishes to choose from for a wedding. Each resident likes
at least one dish and each dish is liked by at least one resident. A guest list is suitable
if each dish is liked by someone on the list. A Kamber group is a set of residents that
meets every suitable list.

Prove that if no proper subset of a Kamber group is a Kamber group, then there is a dish
that everyone in the group likes.

## Solution

Let $K$ be such a group. The list consisting of everyone outside $K$ cannot be suitable,
since it misses $K$. Hence there is a dish that nobody outside $K$ likes.

Let $L$ be the set of all residents who like this dish. Every suitable list meets $L$,
so $L$ is itself a Kamber group. Since $L\subseteq K$, minimality gives $L=K$. $\square$
-/

namespace Bariz.Turkey.MO2017.P1

variable {Person Dish : Type} (likes : Person → Dish → Prop)

@[expose] public def Suitable (L : Set Person) : Prop :=
  ∀ d, ∃ x ∈ L, likes x d

@[expose] public def Kamber (K : Set Person) : Prop :=
  ∀ L, Suitable likes L → ∃ x ∈ L, x ∈ K

/-- The argument works for any numbers of residents and dishes. -/
public theorem solution (K : Set Person) (hK : Kamber likes K)
    (hmin : ∀ L, L ⊆ K → Kamber likes L → L = K) :
    ∃ d, ∀ x ∈ K, likes x d := by
  classical
  have h : ¬ Suitable likes Kᶜ := by
    intro hs
    obtain ⟨x, hx, hk⟩ := hK Kᶜ hs
    exact hx hk
  obtain ⟨d, hd⟩ := not_forall.mp h
  let L := {x | likes x d}
  have hsub : L ⊆ K := by
    intro x hx
    exact Classical.byContradiction fun hk => hd ⟨x, hk, hx⟩
  have hL : Kamber likes L := fun _ hs => hs d
  exact ⟨d, fun x hx => show x ∈ L from (hmin L hsub hL).symm ▸ hx⟩

end Bariz.Turkey.MO2017.P1
