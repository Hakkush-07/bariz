module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Bounds.Defs
import Mathlib.Data.Finset.Max

/-!
# Turkey EGMO Team Selection Test 2020, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2192597p16436130)

## Restatement

Every square of a $2020\times2020$ board is red or white. In any rectangle
formed by two rows and two columns, two corners on the same side have the
same colour. Find the least possible total number of monochromatic rows
and columns.

## Solution

**Answer.** $2$, for any positive side length $n$.

Identify each row with the set of columns in which it is red. Any two of
these sets are comparable by inclusion, since otherwise we could find a
rectangle whose colours alternate.

Take a row with the most red squares. Either the whole row is red, or any
column where it is white is entirely white. Similarly there is a white
row or a red column. Thus we have at least two monochromatic lines.

Conversely, colour square $(i,j)$ red if $i\le j$ and white otherwise.
The sets of red squares in the rows are nested, and the only monochromatic
lines are the first row and the last column. $\square$
-/

namespace Bariz.Turkey.GTST2020.P4

open Finset

variable {n : ℕ}

public abbrev Board (n : ℕ) := Fin n → Fin n → Bool

@[expose] public def Valid (B : Board n) : Prop :=
  ∀ i j x y, B i x = B i y ∨ B j x = B j y ∨ B i x = B j x ∨ B i y = B j y

@[expose] public def rows (B : Board n) : Finset (Fin n) :=
  univ.filter fun i => ∃ b, ∀ j, B i j = b

@[expose] public def count (B : Board n) := (rows B).card + (rows (flip B)).card

private lemma alternative {B : Board n} (hn : 0 < n) (h : Valid B) (b : Bool) :
    (∃ i, ∀ j, B i j = b) ∨ (∃ j, ∀ i, B i j = !b) := by
  let S (i : Fin n) := univ.filter (fun j => B i j = b)
  obtain ⟨i, _, hi⟩ := exists_max_image univ (fun i => (S i).card) ⟨⟨0, hn⟩, mem_univ _⟩
  by_cases full : ∀ j, B i j = b
  · exact Or.inl ⟨i, full⟩
  push Not at full
  obtain ⟨x, hx⟩ := full
  right
  refine ⟨x, ?_⟩
  intro j
  by_contra bad
  have eq : B j x = b := by cases b <;> cases e : B j x <;> simp_all
  have lt : S i ⊂ S j := by
    constructor
    · intro y hy
      have iy := (mem_filter.mp hy).2
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      have rect := h i j x y
      cases b <;> cases ex : B i x <;> cases ey : B j y <;>
        simp_all
    · exact fun rev => hx (mem_filter.mp (rev (mem_filter.mpr ⟨mem_univ _, eq⟩))).2
  exact (card_lt_card lt).not_ge (hi j (mem_univ _))

private lemma line {B : Board n} {i : Fin n} {b : Bool} (hi : ∀ j, B i j = b) :
    i ∈ rows B := mem_filter.mpr ⟨mem_univ _, b, hi⟩

private lemma both {B : Board n} {i j : Fin n} (a : ∀ x, B i x = true)
    (b : ∀ x, B j x = false) : 2 ≤ (rows B).card := by
  have ne : i ≠ j := by rintro rfl; have := a i; simp [b] at this
  exact one_lt_card.mpr ⟨_, line a, _, line b, ne⟩

private lemma lower {B : Board n} (hn : 0 < n) (h : Valid B) : 2 ≤ count B := by
  unfold count
  rcases alternative hn h true with ⟨i, hi⟩ | ⟨i, hi⟩ <;>
    rcases alternative hn h false with ⟨j, hj⟩ | ⟨j, hj⟩
  · exact (both hi hj).trans (Nat.le_add_right _ _)
  · exact Nat.add_le_add (card_pos.mpr ⟨i, line hi⟩)
      (card_pos.mpr ⟨j, line (B := flip B) hj⟩)
  · exact Nat.add_le_add (card_pos.mpr ⟨j, line hj⟩)
      (card_pos.mpr ⟨i, line (B := flip B) hi⟩)
  · exact (both (B := flip B) hj hi).trans (Nat.le_add_left _ _)

private def stairs (n : ℕ) : Board n := fun i j => decide (i ≤ j)

public theorem minimum (n : ℕ) (hn : 0 < n) :
    IsLeast {k | ∃ B : Board n, Valid B ∧ count B = k} 2 := by
  have valid : Valid (stairs n) := by
    intro i j x y
    simp only [stairs, decide_eq_decide]
    omega
  have row : (rows (stairs n)).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro i hi j hj
    obtain ⟨b, hb⟩ := (mem_filter.mp hi).2
    obtain ⟨c, hc⟩ := (mem_filter.mp hj).2
    exact le_antisymm (of_decide_eq_true ((hb j).trans ((hb i).symm.trans (decide_eq_true le_rfl))))
      (of_decide_eq_true ((hc i).trans ((hc j).symm.trans (decide_eq_true le_rfl))))
  have col : (rows (flip (stairs n))).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro i hi j hj
    obtain ⟨b, hb⟩ := (mem_filter.mp hi).2
    obtain ⟨c, hc⟩ := (mem_filter.mp hj).2
    exact le_antisymm (of_decide_eq_true ((hc i).trans ((hc j).symm.trans (decide_eq_true le_rfl))))
      (of_decide_eq_true ((hb j).trans ((hb i).symm.trans (decide_eq_true le_rfl))))
  refine ⟨⟨stairs n, valid, Nat.le_antisymm (Nat.add_le_add row col) (lower hn valid)⟩, ?_⟩
  rintro k ⟨B, h, rfl⟩
  exact lower hn h

public theorem solution : IsLeast {k | ∃ B : Board 2020, Valid B ∧ count B = k} 2 :=
  minimum 2020 (by decide)

end Bariz.Turkey.GTST2020.P4
