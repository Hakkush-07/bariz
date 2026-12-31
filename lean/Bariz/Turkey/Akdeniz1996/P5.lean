module

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Akdeniz University Mathematical Olympiad 1996, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1191644p5815088)

## Restatement

Two circles with centers $O_1,O_2$ meet at $M,N$. The line $O_1M$ meets
the two circles again at $A_1,A_2$, respectively, and the line $O_2M$ meets
them again at $B_1,B_2$, respectively. If $K=A_1B_1\cap A_2B_2$, prove that
$M,N,K$ are collinear.

## Solution

If $A_1=A_2$ or $B_1=B_2$, the common point is $N$, and $K=N$.
Suppose otherwise.

Since $MA_1$ and $MB_2$ are diameters, we have
$$
A_1B_1\perp MB_1,\qquad A_2B_2\perp MA_2.
$$
Thus $B_1$ and $A_2$ lie on the circle with diameter $A_1B_2$.
The radical axes of this circle with the original circles are $A_1B_1$
and $A_2B_2$. Their intersection $K$ has equal powers with respect to
the original circles, so it lies on their radical axis $MN$. $\square$

## Formalization

With origin $M$ and basis $\overrightarrow{MO_1},\overrightarrow{MO_2}$,
let $a,b,c$ be the entries of the Gram matrix. A point $(x,y)$ has
squared distance $ax^2+2bxy+cy^2$ from $M$. On the first circle this
equals $2(ax+by)$, and on the second it equals $2(bx+cy)$.
We derive both chord equations and verify the radical axis equation directly.
-/

namespace Bariz.Turkey.Akdeniz1996.P5

public structure Point where
  x : ℝ
  y : ℝ

@[expose] public def line (X Y Z : Point) : Prop :=
  (Y.x - X.x) * (Z.y - X.y) = (Y.y - X.y) * (Z.x - X.x)

@[expose] public noncomputable def normSq (a b c : ℝ) (X : Point) : ℝ :=
  a * X.x ^ 2 + 2 * b * X.x * X.y + c * X.y ^ 2

@[expose] public def first (a b c : ℝ) (X : Point) : Prop :=
  normSq a b c X = 2 * (a * X.x + b * X.y)

@[expose] public def second (a b c : ℝ) (X : Point) : Prop :=
  normSq a b c X = 2 * (b * X.x + c * X.y)

variable {a b c : ℝ} {N K : Point}

lemma radical_axis (det : 0 < a * c - b ^ 2)
    (n : (a - b) * N.x + (b - c) * N.y = 0)
    (k : (a - b) * K.x + (b - c) * K.y = 0) :
    line ⟨0, 0⟩ N K := by
  simp only [line, sub_zero]
  by_cases h : a - b = 0
  · have ne : b - c ≠ 0 := by
      intro he
      rw [sub_eq_zero.mp h, sub_eq_zero.mp he] at det
      linarith
    apply mul_left_cancel₀ ne
    linear_combination N.x * k - K.x * n
  · apply mul_left_cancel₀ h
    linear_combination K.y * n - N.y * k

/-- The four nonzero coordinates select the intersections other than M. -/
public theorem solution {r s t u : ℝ} (ha : 0 < a) (hc : 0 < c)
    (det : 0 < a * c - b ^ 2) (n₁ : first a b c N) (n₂ : second a b c N)
    (A₁ : r ≠ 0 ∧ first a b c ⟨r, 0⟩) (A₂ : s ≠ 0 ∧ second a b c ⟨s, 0⟩)
    (B₁ : t ≠ 0 ∧ first a b c ⟨0, t⟩) (B₂ : u ≠ 0 ∧ second a b c ⟨0, u⟩)
    (k₁ : line ⟨r, 0⟩ ⟨0, t⟩ K) (k₂ : line ⟨s, 0⟩ ⟨0, u⟩ K) :
    line ⟨0, 0⟩ N K := by
  simp only [first, second, normSq] at A₁ A₂ B₁ B₂
  have r2 : r = 2 := by
    apply mul_left_cancel₀ (mul_ne_zero ha.ne' A₁.1)
    linarith [A₁.2]
  have u2 : u = 2 := by
    apply mul_left_cancel₀ (mul_ne_zero hc.ne' B₂.1)
    linarith [B₂.2]
  have a2 : a * s = 2 * b := by
    apply mul_left_cancel₀ A₂.1
    linarith [A₂.2]
  have b1 : c * t = 2 * b := by
    apply mul_left_cancel₀ B₁.1
    linarith [B₁.2]
  simp only [line, r2, u2] at k₁ k₂
  have p : b * K.x + c * K.y = 2 * b := by
    linear_combination -c / 2 * k₁ - (K.x - 2) / 2 * b1
  have q : a * K.x + b * K.y = 2 * b := by
    linear_combination -a / 2 * k₂ - (K.y - 2) / 2 * a2
  unfold first at n₁
  unfold second at n₂
  exact radical_axis det (by linarith) (by linarith)

end Bariz.Turkey.Akdeniz1996.P5
