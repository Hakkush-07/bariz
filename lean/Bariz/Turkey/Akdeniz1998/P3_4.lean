module

public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Akdeniz University Mathematical Olympiad 1998, High School 3, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1192086p5818915)

## Restatement

In how many ways can a $2\times11$ rectangle be tiled by $1\times2$
dominoes without gaps or overlaps?

## Solution

**Answer.** $144$.

Let $T_n$ be the number of tilings of a $2\times n$ rectangle. Clearly
$T_0=T_1=1$. For $n\ge2$, consider the domino covering the top left square.

* If it is vertical, remove the first column. This leaves $T_{n-1}$ choices.
* If it is horizontal, the bottom left square also has to be covered by a
horizontal domino. Removing the first two columns leaves $T_{n-2}$ choices.

Conversely, each tiling of the remaining rectangle extends uniquely in
its respective case. Hence $T_n=T_{n-1}+T_{n-2}$, so $T_n=F_{n+1}$
with $F_0=0$ and $F_1=1$. In particular, $T_{11}=F_{12}=144$. $\square$

## Formalization

Read each row from left to right. A vertical domino occupies one cell
in that row, and a horizontal domino occupies two. The two rows must
agree on the locations of the vertical dominoes. We first prove this
forces both rows to have the same pattern.
-/

namespace Bariz.Turkey.Akdeniz1998.P3_4

/-- One row, read from left to right. A single square is the half of a
vertical domino in this row. A pair is a whole horizontal domino. -/
public inductive Row : ℕ → Type
  | empty : Row 0
  | single {n} (rest : Row n) : Row (n + 1)
  | pair {n} (rest : Row n) : Row (n + 2)

@[expose] public def Row.vertical : {n : ℕ} → Row n → ℕ → Bool
  | _, .empty, _ => false
  | _, .single _, 0 => true
  | _, .single rest, i + 1 => rest.vertical i
  | _, .pair _, 0 => false
  | _, .pair _, 1 => false
  | _, .pair rest, i + 2 => rest.vertical i

public structure Tiling (n : ℕ) where
  top : Row n
  bottom : Row n
  agree : ∀ i, top.vertical i = bottom.vertical i

private lemma same_pattern {n : ℕ} (a b : Row n)
    (h : ∀ i, a.vertical i = b.vertical i) : a = b := by
  induction a with
  | empty => cases b; rfl
  | single a ih =>
    cases b with
    | single b => exact congrArg Row.single (ih b (fun i => h (i + 1)))
    | pair b => have := h 0; simp [Row.vertical] at this
  | pair a ih =>
    cases b with
    | single b => have := h 0; simp [Row.vertical] at this
    | pair b => exact congrArg Row.pair (ih b (fun i => h (i + 2)))

private def readTop (n : ℕ) : Tiling n ≃ Row n where
  toFun t := t.top
  invFun r := ⟨r, r, fun _ => rfl⟩
  left_inv t := by
    obtain ⟨a, b, h⟩ := t
    obtain rfl := same_pattern a b h
    rfl
  right_inv _ := rfl

/-- Remove either the first vertical domino or the first two horizontal ones. -/
private def splitFirst (n : ℕ) : Row (n + 2) ≃ Row n ⊕ Row (n + 1) where
  toFun
    | .pair r => .inl r
    | .single r => .inr r
  invFun
    | .inl r => .pair r
    | .inr r => .single r
  left_inv r := by cases r <;> rfl
  right_inv s := by cases s <;> rfl

private def index : (n : ℕ) → Row n ≃ Fin (Nat.fib (n + 1))
  | 0 =>
      { toFun := fun _ => ⟨0, by decide⟩
        invFun := fun _ => .empty
        left_inv := by intro r; cases r; rfl
        right_inv := by intro i; apply Fin.ext; have := i.isLt; simp at *; omega }
  | 1 =>
      { toFun := fun _ => ⟨0, by decide⟩
        invFun := fun _ => .single .empty
        left_inv := by intro r; cases r with | single t => cases t; rfl
        right_inv := by intro i; apply Fin.ext; have := i.isLt; simp at *; omega }
  | n + 2 =>
      (splitFirst n).trans (((index n).sumCongr (index (n + 1))).trans
        (finSumFinEquiv.trans (finCongr Nat.fib_add_two.symm)))

public theorem count (n : ℕ) : Nat.card (Tiling n) = Nat.fib (n + 1) := by
  rw [Nat.card_congr ((readTop n).trans (index n)), Nat.card_fin]

public theorem solution : Nat.card (Tiling 11) = 144 := by
  rw [count]
  decide

end Bariz.Turkey.Akdeniz1998.P3_4
