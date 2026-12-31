module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Nat.Dist
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic

/-!
# Turkey Mathematical Olympiad 2025, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3733884p36710229)

## Restatement

Let $m,n$ be positive integers. An $m\times n$ board is tiled by $1\times 2$
and $2\times 1$ dominoes. Colour the horizontal dominoes red and the vertical
ones blue. Prove that the number of unit edges separating red and blue squares
is even.

## Solution

In fact every cut between two consecutive rows or columns contributes an even
number. Count the red squares in the two rows bordering a horizontal cut.
Their total is even because each horizontal domino contributes two. A pair
of squares across the cut contributes one to this count exactly when its
colours differ, so the number of changes is even. For a vertical cut, count
blue squares in the two columns instead. $\square$
-/

open Finset

namespace Bariz.Turkey.MO2025.P2

/-- Each cell is paired with an adjacent cell, and the pairing is mutual. -/
public structure Tiling (m n : ℕ) where
  mate : Fin m × Fin n → Fin m × Fin n
  pair : Function.Involutive mate
  adjacent : ∀ p, Nat.dist p.1 (mate p).1 + Nat.dist p.2 (mate p).2 = 1

variable {m n : ℕ}

@[expose] public def Tiling.red (T : Tiling m n) (i : Fin m) (j : Fin n) : Bool :=
  decide ((T.mate (i,j)).1 = i)

/-- Count the color changes across one cut. -/
@[expose] public def changes (f g : Fin n → Bool) : ℕ :=
  #{j | f j ≠ g j}

/-- Dimensions m+1 and n+1 range over all positive board sizes. -/
@[expose] public def mixedEdges (T : Tiling (m + 1) (n + 1)) : ℕ :=
  (∑ i : Fin m, changes (T.red i.castSucc) (T.red i.succ)) +
  ∑ j : Fin n, changes (fun i => T.red i j.castSucc) (fun i => T.red i j.succ)

/-- The cells of the chosen color on a line come in disjoint pairs. -/
lemma paired (f : Fin n → Bool) (color : Bool) (mate : Fin n → Fin n)
    (h : ∀ i, f i = color → f (mate i) = color ∧ mate i ≠ i ∧ mate (mate i) = i) :
    (∑ i, if f i = color then 1 else 0 : ZMod 2) = 0 := by
  rw [← sum_filter]
  refine sum_involution (fun i _ => mate i) (fun _ _ => by decide) ?_ ?_ ?_
  · exact fun i hi _ => (h i (mem_filter.mp hi).2).2.1
  · exact fun i hi => mem_filter.mpr ⟨mem_univ _, (h i (mem_filter.mp hi).2).1⟩
  · exact fun i hi => (h i (mem_filter.mp hi).2).2.2

lemma cut (f g : Fin n → Bool) (color : Bool)
    (hf : (∑ i, if f i = color then 1 else 0 : ZMod 2) = 0)
    (hg : (∑ i, if g i = color then 1 else 0 : ZMod 2) = 0) :
    (changes f g : ZMod 2) = 0 := by
  have diff (a b : Bool) : (if a ≠ b then 1 else 0 : ZMod 2) =
      (if a = color then 1 else 0) + (if b = color then 1 else 0) := by
    cases color <;> cases a <;> cases b <;> decide
  rw [changes, ← sum_boole, sum_congr rfl (fun i _ => diff (f i) (g i)),
    sum_add_distrib, hf, hg, add_zero]

lemma distinct (T : Tiling m n) (p : Fin m × Fin n) : T.mate p ≠ p := by
  intro e
  have h := T.adjacent p
  simp [e] at h

lemma red_row (T : Tiling m n) (i : Fin m) :
    (∑ j, if T.red i j = true then 1 else 0 : ZMod 2) = 0 := by
  refine paired _ _ (fun j => (T.mate (i,j)).2) ?_
  intro j hj
  have row : (T.mate (i,j)).1 = i := of_decide_eq_true hj
  have e : T.mate (i,(T.mate (i,j)).2) = (i,j) := by
    rw [show (i,(T.mate (i,j)).2) = T.mate (i,j) from Prod.ext row.symm rfl, T.pair]
  exact ⟨by simp [Tiling.red, e], fun h => distinct T _ (Prod.ext row h), congrArg Prod.snd e⟩

lemma blue_col (T : Tiling m n) (j : Fin n) :
    (∑ i, if T.red i j = false then 1 else 0 : ZMod 2) = 0 := by
  refine paired _ _ (fun i => (T.mate (i,j)).1) ?_
  intro i hi
  have row : (T.mate (i,j)).1 ≠ i := of_decide_eq_false hi
  have col : (T.mate (i,j)).2 = j := by
    have h := T.adjacent (i,j)
    simp only [Nat.dist] at h
    omega
  have e : T.mate ((T.mate (i,j)).1,j) = (i,j) := by
    rw [show ((T.mate (i,j)).1,j) = T.mate (i,j) from Prod.ext rfl col.symm, T.pair]
  exact ⟨by simp [Tiling.red, e, row.symm], row, congrArg Prod.fst e⟩

public theorem solution (T : Tiling (m + 1) (n + 1)) : Even (mixedEdges T) := by
  rw [even_iff_two_dvd, ← ZMod.natCast_eq_zero_iff, mixedEdges, Nat.cast_add,
    Nat.cast_sum, Nat.cast_sum]
  refine (congrArg₂ (· + ·) ?_ ?_).trans (zero_add (0 : ZMod 2))
  · exact sum_eq_zero fun i _ => cut _ _ true (red_row T i.castSucc) (red_row T i.succ)
  · exact sum_eq_zero fun j _ => cut _ _ false (blue_col T j.castSucc) (blue_col T j.succ)

end Bariz.Turkey.MO2025.P2
