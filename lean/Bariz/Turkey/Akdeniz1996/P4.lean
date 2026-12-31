module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Data.Finset.Card

/-!
# Akdeniz University Mathematical Olympiad 1996, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1191642p5815081)

## Restatement

Among every three of $25$ points in the plane, two are less than $1$ cm
apart. Prove that some disk of radius $1$ cm contains at least $13$ of
the points.

## Solution

Choose any point $A$. If every other point is less than $1$ cm from $A$,
we are done. Otherwise choose $B$ with $AB\ge 1$. Applying the condition
to $A,B$ and any third point, we see that the two open unit disks centered
at $A$ and $B$ cover all $25$ points. Thus one of them contains at least
$13$ points. $\square$
-/

namespace Bariz.Turkey.Akdeniz1996.P4

open Finset

variable {X : Type*} [MetricSpace X]

/-- No special property of the plane is needed. -/
lemma cover {S : Finset X} {r : ℝ} {k : ℕ} (hr : 0 < r) (count : 2 * k < S.card)
    (close : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → b ≠ c → a ≠ c →
      dist a b < r ∨ dist b c < r ∨ dist a c < r) :
    ∃ a ∈ S, k + 1 ≤ (S.filter fun c => dist a c < r).card := by
  classical
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < S.card by omega)
  let disk (p : X) := S.filter fun c => dist p c < r
  by_cases all : ∀ b ∈ S, dist a b < r
  · exact ⟨a, ha, by rw [filter_true_of_mem all]; omega⟩
  push Not at all
  obtain ⟨b, hb, far⟩ := all
  have ne : a ≠ b := by rintro rfl; rw [dist_self] at far; exact hr.not_ge far
  have union : S ⊆ disk a ∪ disk b := by
    intro c hc
    simp only [disk, mem_union, mem_filter, hc, true_and]
    by_cases bc : b = c
    · right; rwa [bc, dist_self]
    by_cases ac : a = c
    · left; rwa [ac, dist_self]
    exact ((close a ha b hb c hc ne bc ac).resolve_left far.not_gt).symm
  have size := (card_le_card union).trans (card_union_le _ _)
  by_cases enough : k + 1 ≤ (disk a).card
  · exact ⟨a, ha, enough⟩
  · exact ⟨b, hb, show k + 1 ≤ (disk b).card by omega⟩

public theorem solution (S : Finset X) (size : S.card = 25)
    (close : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → b ≠ c → a ≠ c →
      dist a b < 1 ∨ dist b c < 1 ∨ dist a c < 1) :
    ∃ a ∈ S, 13 ≤ (S.filter fun c => dist a c < 1).card :=
  cover (k := 12) one_pos (by omega) close

end Bariz.Turkey.Akdeniz1996.P4
