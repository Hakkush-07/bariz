module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Card

/-!
# Turkey Junior Mathematical Olympiad 2002, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h517069p2908771)

## Restatement

A board consists of a rectangle four squares wide and five squares high,
with an extra column of two squares attached on the right at the bottom.
It is tiled by L-shaped pieces of two kinds. Each has a straight arm of
two or three squares, with one more square attached at a right angle
at an end of the arm. How many three-square pieces can there be?

## Solution

Let $a$ and $b$ count the three-square and four-square pieces, respectively.
The area gives $3a+4b=22$, so $a\equiv2\pmod4$ and $a\le7$.
Thus $a$ must be $2$ or $6$.

Both values are possible. Equal letters form one piece in each of these
tilings.
$$
\begin{matrix}
B&D&D&D&\\
B&D&F&F&\\
B&B&C&F&\\
A&C&C&F&E\\
A&A&E&E&E
\end{matrix}
\qquad
\begin{matrix}
C&C&C&F&\\
C&B&F&F&\\
B&B&E&E&\\
A&A&D&E&G\\
A&D&D&G&G
\end{matrix}
$$
$\square$
-/

namespace Bariz.Turkey.JMO2002.P2

open Finset

public abbrev Cell := ℤ × ℤ

@[expose] public def board : Finset Cell :=
  (Icc 0 3 ×ˢ Icc 0 4) ∪ ({4} ×ˢ Icc 0 1)

/-- An L is described by its size, corner, direction of the long arm and handedness. -/
public structure Piece where
  large : Bool
  x : ℤ
  y : ℤ
  dir : Fin 4
  flip : Bool

@[expose] public def offsets (large : Bool) (dir : Fin 4) (flip : Bool) : Finset Cell :=
  let (u, v) := (match dir with
    | 0 => (1, 0)
    | 1 => (0, 1)
    | 2 => (-1, 0)
    | 3 => (0, -1) : Cell)
  let side := if flip then (-v, u) else (v, -u)
  let small : Finset Cell := {(0, 0), (u, v), side}
  if large then insert (2 * u, 2 * v) small else small

@[expose] public def Piece.cells (p : Piece) : Finset Cell :=
  (offsets p.large p.dir p.flip).image fun z => (p.x + z.1, p.y + z.2)

@[expose] public def covered : List Piece → Finset Cell
  | [] => ∅
  | p :: ps => p.cells ∪ covered ps

@[expose] public def Possible (a : ℕ) :=
  ∃ ps : List Piece, ps.Pairwise (fun p q => Disjoint p.cells q.cells) ∧
    covered ps = board ∧ ps.countP (fun p => !p.large) = a

private lemma size (p : Piece) : p.cells.card = if p.large then 4 else 3 := by
  have sizes : ∀ (b : Bool) (d : Fin 4) (f : Bool),
      (offsets b d f).card = if b then 4 else 3 := by decide
  unfold Piece.cells
  rw [card_image_of_injOn, sizes]
  rintro ⟨i, j⟩ _ ⟨k, l⟩ _ h
  simp only [Prod.mk.injEq, add_right_inj] at h
  exact Prod.ext h.1 h.2

private lemma area (ps : List Piece)
    (h : ps.Pairwise (fun p q => Disjoint p.cells q.cells)) :
    (covered ps).card = 3 * ps.countP (fun p => !p.large) + 4 * ps.countP Piece.large := by
  induction ps with
  | nil => simp [covered]
  | cons p ps ih =>
    obtain ⟨dis, hps⟩ := List.pairwise_cons.mp h
    have sep : Disjoint p.cells (covered ps) := by
      clear h hps ih
      induction ps with
      | nil => simp [covered]
      | cons q qs prev =>
        rw [covered, disjoint_union_right]
        exact ⟨dis q (by simp), prev fun r hr => dis r (by simp [hr])⟩
    rw [covered, card_union_of_disjoint sep, size, ih hps]
    cases hp : p.large <;> simp [hp] <;> omega

private def two : List Piece :=
  [⟨false, 0, 0, 1, false⟩, ⟨true, 0, 2, 1, false⟩, ⟨false, 2, 1, 2, false⟩,
   ⟨true, 1, 4, 0, false⟩, ⟨true, 4, 0, 2, false⟩, ⟨true, 3, 3, 3, false⟩]

private def six : List Piece :=
  [⟨false, 0, 1, 0, false⟩, ⟨false, 1, 2, 2, false⟩, ⟨true, 0, 4, 0, false⟩,
   ⟨false, 2, 0, 2, false⟩, ⟨false, 3, 2, 3, false⟩, ⟨false, 3, 3, 2, false⟩,
   ⟨false, 4, 0, 2, false⟩]

public theorem solution (a : ℕ) : Possible a ↔ a = 2 ∨ a = 6 := by
  constructor
  · rintro ⟨ps, h, eq, rfl⟩
    have count := area ps h
    rw [eq, show board.card = 22 by decide] at count
    omega
  · rintro (rfl | rfl)
    · exact ⟨two, by decide +kernel⟩
    · exact ⟨six, by decide +kernel⟩

end Bariz.Turkey.JMO2002.P2
