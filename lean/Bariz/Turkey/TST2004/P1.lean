module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Turkey Team Selection Test 2004, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h490129p2748270)

## Restatement

An $11\times11$ board is tiled with one unit square and forty
$1\times3$ rectangles, which may be placed horizontally or vertically.
Where can the unit square lie?

## Solution

Number the rows and columns from $1$ to $11$. The answer consists of
the nine cells whose two coordinates belong to $\{3,6,9\}$.

First color $(i,j)$ according to $i+j$ modulo $3$. Every rectangle
covers one cell of each color. The color $0$ occurs $41$ times, so the
unit square must have $i+j\equiv0\pmod3$. Coloring instead by $i-j$
gives $i-j\equiv0\pmod3$ in the same way. Thus $3\mid i$ and $3\mid j$.

Conversely, center a $5\times5$ square on any such cell. The strips
above and below this square have heights divisible by $3$, so tile
them vertically. In the five middle rows, both side strips have widths
divisible by $3$, so tile them horizontally. Finally, the following
pattern tiles the middle square, with each letter representing a rectangle
and the dot the unit square.
$$
\begin{matrix}
A&A&A&B&C\\
D&D&D&B&C\\
E&F&\cdot&B&C\\
E&F&G&G&G\\
E&F&H&H&H
\end{matrix}
$$
$\square$
-/

namespace Bariz.Turkey.TST2004.P1

open Finset

public abbrev Cell := ℕ × ℕ

/-- A disjoint union of $k$ horizontal or vertical bars. -/
public inductive Cover : Finset Cell → ℕ → Prop
  | empty : Cover ∅ 0
  | horizontal (a b : ℕ) : Cover {(a, b), (a + 1, b), (a + 2, b)} 1
  | vertical (a b : ℕ) : Cover {(a, b), (a, b + 1), (a, b + 2)} 1
  | join {s t : Finset Cell} {k l : ℕ} :
      Cover s k → Cover t l → Disjoint s t → Cover (s ∪ t) (k + l)

@[expose] public def board : Finset Cell := Ico 1 12 ×ˢ Ico 1 12

/-- Pick out the residue zero for either of the two diagonal colorings. -/
private def weight (d : Bool) (s : Finset Cell) : ℕ :=
  ∑ p ∈ s, if (p.1 + (if d then 1 else 2) * p.2) % 3 = 0 then 1 else 0

private lemma invariant {s : Finset Cell} {k} (hs : Cover s k) (d : Bool) :
    weight d s = k := by
  induction hs with
  | empty => simp [weight]
  | horizontal a b =>
    cases d <;> simp [weight, sum_insert] <;> split_ifs <;> omega
  | vertical a b =>
    cases d <;> simp [weight, sum_insert] <;> split_ifs <;> omega
  | join _ _ dis h₁ h₂ => exact (sum_union dis).trans (congrArg₂ (· + ·) h₁ h₂)

private lemma board_weight (d : Bool) : weight d board = 41 := by
  cases d <;> decide +kernel

private def Tiled (s : Finset Cell) := ∃ k, Cover s k

private lemma Tiled.join {s t : Finset Cell} (hs : Tiled s) (ht : Tiled t)
    (dis : Disjoint s t) : Tiled (s ∪ t) := by
  obtain ⟨k, hk⟩ := hs
  obtain ⟨l, hl⟩ := ht
  exact ⟨k + l, hk.join hl dis⟩

private def rect (x y w h : ℕ) : Finset Cell := Ico x (x + w) ×ˢ Ico y (y + h)

private lemma in_rect {p : Cell} {x y w h : ℕ} :
    p ∈ rect x y w h ↔ (x ≤ p.1 ∧ p.1 < x + w) ∧ (y ≤ p.2 ∧ p.2 < y + h) := by
  simp [rect]

private lemma wide (x y h k : ℕ) : Tiled (rect x y (3 * k) h) := by
  induction k with
  | zero => simpa [rect, Tiled] using (show Tiled ∅ from ⟨0, Cover.empty⟩)
  | succ k ih =>
    let u := x + 3 * k
    have strip : Tiled (rect u y 3 h) := by
      clear ih
      induction h with
      | zero => simpa [rect, Tiled] using (show Tiled ∅ from ⟨0, Cover.empty⟩)
      | succ h prev =>
        let t : Finset Cell := {(u, y + h), (u + 1, y + h), (u + 2, y + h)}
        have split : rect u y 3 (h + 1) = rect u y 3 h ∪ t := by
          ext ⟨a, b⟩
          simp only [t, mem_union, in_rect, mem_insert, mem_singleton, Prod.mk.injEq]
          omega
        rw [split]
        refine prev.join ⟨1, Cover.horizontal _ _⟩ (disjoint_left.mpr ?_)
        rintro ⟨a, b⟩ ha hb
        simp only [t, in_rect, mem_insert, mem_singleton, Prod.mk.injEq] at ha hb
        omega
    have split : rect x y (3 * (k + 1)) h = rect x y (3 * k) h ∪ rect u y 3 h := by
      ext p
      simp only [mem_union, in_rect, u]
      omega
    rw [split]
    refine ih.join strip (disjoint_left.mpr fun p hp hq => ?_)
    simp only [in_rect, u] at hp hq
    omega

private lemma tall (x y w k : ℕ) : Tiled (rect x y w (3 * k)) := by
  induction k with
  | zero => simpa [rect, Tiled] using (show Tiled ∅ from ⟨0, Cover.empty⟩)
  | succ k ih =>
    let v := y + 3 * k
    have strip : Tiled (rect x v w 3) := by
      clear ih
      induction w with
      | zero => simpa [rect, Tiled] using (show Tiled ∅ from ⟨0, Cover.empty⟩)
      | succ w prev =>
        let t : Finset Cell := {(x + w, v), (x + w, v + 1), (x + w, v + 2)}
        have split : rect x v (w + 1) 3 = rect x v w 3 ∪ t := by
          ext ⟨a, b⟩
          simp only [t, mem_union, in_rect, mem_insert, mem_singleton, Prod.mk.injEq]
          omega
        rw [split]
        refine prev.join ⟨1, Cover.vertical _ _⟩ (disjoint_left.mpr ?_)
        rintro ⟨a, b⟩ ha hb
        simp only [t, in_rect, mem_insert, mem_singleton, Prod.mk.injEq] at ha hb
        omega
    have split : rect x y w (3 * (k + 1)) = rect x y w (3 * k) ∪ rect x v w 3 := by
      ext p
      simp only [mem_union, in_rect, v]
      omega
    rw [split]
    refine ih.join strip (disjoint_left.mpr fun p hp hq => ?_)
    simp only [in_rect, v] at hp hq
    omega

private lemma center (x y : ℕ) : Tiled ((rect x y 5 5).erase (x + 2, y + 2)) := by
  have split : (rect x y 5 5).erase (x + 2, y + 2) =
      (rect x y 3 2 ∪ rect (x + 3) y 2 3) ∪
      (rect x (y + 2) 2 3 ∪ rect (x + 2) (y + 3) 3 2) := by
    ext ⟨a, b⟩
    simp only [mem_union, in_rect, mem_erase, ne_eq, Prod.mk.injEq]
    omega
  rw [split]
  refine ((wide x y 2 1).join (tall (x + 3) y 2 1) ?_).join
    ((tall x (y + 2) 2 1).join (wide (x + 2) (y + 3) 2 1) ?_) ?_
  all_goals
    refine disjoint_left.mpr fun p hp hq => ?_
    simp only [mem_union, in_rect] at hp hq
    omega

private lemma construct (i j : ℕ) (hi : i ≤ 2) (hj : j ≤ 2) :
    Tiled (board.erase (3 * i + 3, 3 * j + 3)) := by
  let x := 1 + 3 * i
  let y := 1 + 3 * j
  have split : board.erase (3 * i + 3, 3 * j + 3) =
      ((rect x y 5 5).erase (x + 2, y + 2) ∪
        (rect 1 y (3 * i) 5 ∪ rect (x + 5) y (3 * (2 - i)) 5)) ∪
      (rect 1 1 11 (3 * j) ∪ rect 1 (y + 5) 11 (3 * (2 - j))) := by
    ext ⟨a, b⟩
    simp only [mem_union, in_rect, mem_erase, ne_eq, Prod.mk.injEq, board,
      mem_product, mem_Ico, x, y]
    omega
  rw [split]
  refine ((center x y).join ((wide 1 y 5 i).join (wide (x + 5) y 5 (2 - i)) ?_) ?_).join
    ((tall 1 1 11 j).join (tall 1 (y + 5) 11 (2 - j)) ?_) ?_
  all_goals
    refine disjoint_left.mpr fun p hp hq => ?_
    simp only [mem_union, in_rect, mem_erase, x, y] at hp hq
    omega

public theorem solution {a b : ℕ} (h : (a, b) ∈ board) :
    Cover (board.erase (a, b)) 40 ↔ a % 3 = 0 ∧ b % 3 = 0 := by
  have sum (d) : weight d (board.erase (a, b)) +
      (if (a + (if d then 1 else 2) * b) % 3 = 0 then 1 else 0) = 41 :=
    (sum_erase_add _ _ h).trans (board_weight d)
  constructor
  · intro cov
    have h₁ := sum true
    have h₂ := sum false
    rw [invariant cov] at h₁ h₂
    simp at h₁ h₂
    split_ifs at h₁ h₂ <;> omega
  · rintro ⟨ha, hb⟩
    have bounds := h
    simp only [board, mem_product, mem_Ico] at bounds
    obtain ⟨k, hk⟩ := construct (a / 3 - 1) (b / 3 - 1) (by omega) (by omega)
    rw [show 3 * (a / 3 - 1) + 3 = a by omega, show 3 * (b / 3 - 1) + 3 = b by omega] at hk
    have hh := sum true
    rw [invariant hk] at hh
    simp only [ite_true, one_mul] at hh
    have : k = 40 := by split_ifs at hh <;> omega
    exact this ▸ hk

end Bariz.Turkey.TST2004.P1
