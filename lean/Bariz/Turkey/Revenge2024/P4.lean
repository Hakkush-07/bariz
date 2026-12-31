module

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Turkey Olympic Revenge 2024, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3373541p31408074)

## Restatement

The tangents to the circumcircle $\Gamma$ of triangle $ABC$ at $B,C$ meet
at $E$. Let $F$ be a point on line $BC$ outside the segment $BC$, and $G$
the midpoint of $EF$. Lines $GB,GC$ meet $\Gamma$ again at $I,H$, respectively.
Let $M$ be the midpoint of $BC$. Prove that $F,I,H,M$ lie on a circle.

Proposed by Mehmet Can Baştemir

## Solution

In fact $G$ lies on this circle as well.

Let $O$ be the center of $\Gamma$. We have $EM\perp BC$, hence $GE=GF=GM$.
Take the midpoint
$N$ of $BE$. Since $OB\perp BE$, we have
$$
NO^2-OB^2=NB^2=NE^2.
$$
Thus $N$ lies on the radical axis of $\Gamma$ and the point circle at $E$.
This axis is parallel to $BC$, so it contains $G$ as well. Consequently
$$
GB\cdot GI=GC\cdot GH=GE^2.
$$
Inversion with center $G$ and radius $GE$ takes $B,C$ to $I,H$, respectively,
and fixes $F,M$. Thus the image of $BC$ is the required circle. $\square$

## Formalization

Take $M=(0,0)$, $B=(-1,0)$, $C=(1,0)$, $E=(0,e)$ and $F=(f,0)$.
The condition that $BE$ is tangent gives $oe=-1$, where $O=(0,o)$.
Substitution on either secant gives the equation
$2e(x^2+y^2)=2efx+(e^2-f^2)y$ for the image circle.
-/

namespace Bariz.Turkey.Revenge2024.P4

public structure Point where
  x : ℝ
  y : ℝ

@[expose] public def base (b : ℝ) : Point := ⟨b, 0⟩

/-- Use the circle with equation x² + y² = ux + vy. It passes through M. -/
@[expose] public def onCircle (u v : ℝ) (X : Point) : Prop :=
  X.x ^ 2 + X.y ^ 2 = u * X.x + v * X.y

/-- X is the second intersection of the circumcircle with the secant from
(b,0) through G = (f/2,e/2). -/
@[expose] public def second (o e f b : ℝ) (X : Point) : Prop :=
  X.x ^ 2 + X.y ^ 2 = 1 + 2 * o * X.y ∧ X ≠ base b ∧
  ∃ t : ℝ, 2 * X.x = 2 * b + t * (f - 2 * b) ∧ 2 * X.y = t * e

variable {o e f b : ℝ} {X : Point}

lemma secant (tangent : o * e = -1) (hb : b ^ 2 = 1) (h : second o e f b X) :
    onCircle f ((e ^ 2 - f ^ 2) / (2 * e)) X := by
  obtain ⟨circle, ne, t, hx, hy⟩ := h
  have ht : t ≠ 0 := by
    intro eq
    subst t
    apply ne
    cases X
    simp only [base, Point.mk.injEq] at *
    constructor <;> linarith
  have eq : 4 * (b * f - 1) + t * (f ^ 2 + e ^ 2 - 4 * b * f + 4) = 0 := by
    apply mul_left_cancel₀ ht
    linear_combination 4 * circle - (2 * X.x + 2 * b + t * (f - 2 * b)) * hx -
      (2 * X.y + t * e - 4 * o) * hy - 4 * (1 - t) ^ 2 * hb + 4 * t * tangent
  have he : e ≠ 0 := by intro zero; rw [zero, mul_zero] at tangent; norm_num at tangent
  have nz : 2 * e ≠ 0 := mul_ne_zero (by norm_num) he
  unfold onCircle
  apply mul_left_cancel₀ nz
  rw [mul_add _ (f * X.x), ← mul_assoc (2 * e) (_ / _), mul_div_cancel₀ _ nz]
  linear_combination 2 * e * circle - e * f * hx + (2 * e * o - (e ^ 2 - f ^ 2) / 2) * hy +
    2 * e * t * tangent - e / 2 * eq

public theorem solution {I H : Point} (tangent : o * e = -1)
    (i : second o e f (-1) I) (h : second o e f 1 H) :
    ∃ u v, onCircle u v (base f) ∧ onCircle u v I ∧ onCircle u v H ∧ onCircle u v (base 0) := by
  refine ⟨f, _, ?_, secant tangent (by norm_num) i, secant tangent (by norm_num) h, ?_⟩
  · simp [base, onCircle, sq]
  · simp [base, onCircle]

end Bariz.Turkey.Revenge2024.P4
