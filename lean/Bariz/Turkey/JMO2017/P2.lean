module

public import Mathlib.Data.Fintype.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Turkey Junior Mathematical Olympiad 2017, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1560960p9543646)

## Restatement

At a chess festival with $2017$ students, each pair of students plays at most one
game. In every game, at least one of the two players plays at most $22$ games
in the entire festival. What is the greatest possible number of games?

## Solution

**Answer.** $22\cdot1995=43890$.

Call a player busy if they play more than $22$ games, and let $h$ be the number
of busy players. No two busy players meet. If $h\ge22$, every game involves one
of the other $2017-h$ players, so there are at most $22(2017-h)\le43890$ games.

If $h\le22$, each busy player plays at most $2017-h$ games. Counting each game
at both ends gives at most
$$
h(2017-h)+22(2017-h)=(22+h)(2017-h)\le 44\cdot1995,
$$
since the difference is $(22-h)(1973-h)$.

Finally, split the students into groups of sizes $22$ and $1995$ and play
exactly the games between the two groups. $\square$
-/

namespace Bariz.Turkey.JMO2017.P2

open Finset

variable {V : Type} [Fintype V]

/-- The entry at $(x,y)$ is the number of games between the two players. -/
@[expose] public def Festival (g : V → V → ℕ) : Prop :=
  (∀ x, g x x = 0) ∧ (∀ x y, g x y = g y x) ∧ (∀ x y, g x y ≤ 1) ∧
    ∀ x y, g x y ≠ 0 → (∑ z, g x z) ≤ 22 ∨ (∑ z, g y z) ≤ 22

private lemma bound (size : Fintype.card V = 2017) (g : V → V → ℕ) (hg : Festival g) :
    (∑ x, ∑ y, g x y) ≤ 2 * 43890 := by
  classical
  let d (x : V) := ∑ y, g x y
  let H := univ.filter fun x => 22 < d x
  have busy (x : V) : x ∈ H ↔ 22 < d x := by simp [H]
  have ordinary : ∑ x ∈ Hᶜ, d x ≤ (Hᶜ).card * 22 := by
    apply sum_le_card_nsmul
    intro x hx
    exact le_of_not_gt (fun h => mem_compl.mp hx ((busy x).mpr h))
  have cross (x : V) (hx : x ∈ H) : d x = ∑ y ∈ Hᶜ, g x y := by
    symm
    apply sum_subset (subset_univ _)
    intro y _ hy
    have hy' : y ∈ H := by simpa using hy
    by_contra h
    exact ((hg.2.2.2 x y h).elim ((busy x).mp hx).not_ge ((busy y).mp hy').not_ge)
  have count := card_add_card_compl H
  rw [size] at count
  change (∑ x, d x) ≤ _
  rw [← sum_add_sum_compl H]
  by_cases small : H.card ≤ 22
  · have bound : ∑ x ∈ H, d x ≤ H.card * (Hᶜ).card := by
      apply sum_le_card_nsmul
      intro x hx
      rw [cross x hx]
      simpa using sum_le_card_nsmul Hᶜ (g x) 1 (fun y _ => hg.2.2.1 x y)
    nlinarith [congrArg (· * H.card) count]
  · have bound : ∑ x ∈ H, d x ≤ ∑ y ∈ Hᶜ, d y := by
      rw [sum_congr rfl cross, sum_comm]
      apply sum_le_sum
      intro y _
      simp_rw [fun x => hg.2.1 x y]
      exact sum_le_sum_of_subset (subset_univ _)
    omega

public theorem solution (V : Type) [Fintype V] (size : Fintype.card V = 2017) :
    (∀ g : V → V → ℕ, Festival g → (∑ x, ∑ y, g x y) / 2 ≤ 43890) ∧
    ∃ g : V → V → ℕ, Festival g ∧ (∑ x, ∑ y, g x y) / 2 = 43890 := by
  classical
  refine ⟨fun g hg => by have := bound size g hg; omega, ?_⟩
  obtain ⟨S, _, hS⟩ := exists_subset_card_eq (s := (univ : Finset V)) (n := 22)
    (by rw [card_univ, size]; decide)
  have hc : (Sᶜ).card = 1995 := by rw [card_compl, size, hS]
  let g (x y : V) : ℕ := if (x ∈ S ↔ y ∈ S) then 0 else 1
  have big (x : V) (hx : x ∈ S) : (∑ y, g x y) = 1995 := by
    rw [← sum_add_sum_compl S,
      sum_const_nat (m := 0) (fun y hy => by simp [g, hx, hy]),
      sum_const_nat (m := 1) (fun y hy => by simp [g, hx, mem_compl.mp hy]), hc]
    simp
  have small (x : V) (hx : x ∈ Sᶜ) : (∑ y, g x y) = 22 := by
    rw [← sum_add_sum_compl S,
      sum_const_nat (m := 1) (fun y hy => by simp [g, mem_compl.mp hx, hy]),
      sum_const_nat (m := 0) (fun y hy => by simp [g, mem_compl.mp hx, mem_compl.mp hy]), hS]
    simp
  refine ⟨g, ⟨fun x => by simp [g], fun x y => by simp only [g, iff_comm (a := x ∈ S)],
    fun x y => by unfold g; split <;> decide, ?_⟩, ?_⟩
  · intro x y h
    by_cases hx : x ∈ S
    · have hy : y ∉ S := fun hy => h (by simp [g, hx, hy])
      exact Or.inr (small y (mem_compl.mpr hy)).le
    · exact Or.inl (small x (mem_compl.mpr hx)).le
  · rw [← sum_add_sum_compl S, sum_const_nat big, sum_const_nat small, hc, hS]
    decide

end Bariz.Turkey.JMO2017.P2
