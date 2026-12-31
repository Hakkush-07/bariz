module

public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Bounds.Defs

import Mathlib.Data.Fintype.Prod

/-!
# Turkey Junior Mathematical Olympiad 2025, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3734793p36720233)

## Restatement

Each square of a $100\times 2025$ chessboard is either empty or contains
one red or white marble. No two squares containing marbles of the same
colour share a vertex or a side. Find the maximum number of marbles.

## Solution

**Answer.** $101300$.

On a $2m\times n$ board, group consecutive rows in pairs and do the same for the
columns, leaving the last column alone if $n$ is odd. Any two squares in the same
block touch, so each block contains at most one marble of each colour. This gives
at most $2m\lceil n/2\rceil$ marbles.

Fill the first, third, fifth, and every subsequent odd column, alternating red
and white down each one. This attains the bound. On the given board the maximum
is $100\cdot1013=101300$. $\square$
-/

namespace Bariz.Turkey.JMO2025.P1

public abbrev Cell (rows cols : ℕ) := Fin rows × Fin cols

variable {rows cols m n : ℕ}

/-- Distinct cells sharing a vertex or a side differ by at most one
in both coordinates. -/
@[expose] public def Touch (p q : Cell rows cols) : Prop :=
  p ≠ q ∧ p.1.val ≤ q.1.val + 1 ∧ q.1.val ≤ p.1.val + 1 ∧
    p.2.val ≤ q.2.val + 1 ∧ q.2.val ≤ p.2.val + 1

/-- S is the set of occupied cells. Only the colors on S matter. -/
@[expose] public def Valid (S : Finset (Cell rows cols)) : Prop :=
  ∃ color : Cell rows cols → Fin 2, ∀ p ∈ S, ∀ q ∈ S, Touch p q → color p ≠ color q

/-- Record the color and the pair of rows and columns containing a marble.
Two marbles with the same record would touch. -/
lemma upper_bound {S : Finset (Cell (2 * m) n)} (h : Valid S) :
    S.card ≤ 2 * m * ((n + 1) / 2) := by
  obtain ⟨color, valid⟩ := h
  let record (p : Cell (2 * m) n) : (Fin 2 × Fin m) × Fin ((n + 1) / 2) :=
    ((color p, ⟨p.1.val / 2, by omega⟩), ⟨p.2.val / 2, by omega⟩)
  have inj : Set.InjOn record S := by
    intro p hp q hq he
    simp only [record, Prod.mk.injEq, Fin.mk.injEq] at he
    obtain ⟨⟨same, row⟩, col⟩ := he
    by_contra ne
    exact valid p hp q hq ⟨ne, by omega, by omega, by omega, by omega⟩ same
  simpa using Finset.card_le_card_of_injOn (t := Finset.univ) record (by simp) inj

/-- Fill every other column, starting with column zero, and alternate colors
down each filled column. -/
lemma construction (rows cols : ℕ) :
    ∃ S : Finset (Cell rows cols), Valid S ∧ S.card = rows * ((cols + 1) / 2) := by
  let place (p : Cell rows ((cols + 1) / 2)) : Cell rows cols :=
    (p.1, ⟨2 * p.2.val, by omega⟩)
  let color (p : Cell rows cols) : Fin 2 := ⟨p.1.val % 2, by omega⟩
  have inj : Function.Injective place := by
    intro p q h
    simp only [place, Prod.mk.injEq, Fin.mk.injEq] at h
    exact Prod.ext h.1 (Fin.ext (by omega))
  refine ⟨Finset.univ.image place, ⟨color, ?_⟩, ?_⟩
  · intro p hp q hq touch same
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨ne, h₁, h₂, h₃, h₄⟩ := touch
    simp only [place, color, Fin.mk.injEq] at h₁ h₂ h₃ h₄ same
    exact ne (congrArg place (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))))
  · rw [Finset.card_image_of_injective _ inj]
    simp [Cell]

public theorem even_rows (m n : ℕ) :
    IsGreatest {k | ∃ S : Finset (Cell (2 * m) n), Valid S ∧ S.card = k}
      (2 * m * ((n + 1) / 2)) := by
  refine ⟨construction _ _, ?_⟩
  rintro _ ⟨S, valid, rfl⟩
  exact upper_bound valid

public theorem solution :
    IsGreatest {k | ∃ S : Finset (Cell 100 2025), Valid S ∧ S.card = k} 101300 :=
  even_rows 50 2025

end Bariz.Turkey.JMO2025.P1
