module

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Akdeniz University Mathematical Olympiad 2011, High School 1, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1192102p5818980)

## Restatement

The tangents to the circumcircle of an acute triangle $ABC$ at $B,C$ meet
at $M$. The line through $M$ parallel to $AB$ meets the circle at $D,E$ and
the line $AC$ at $F$. Prove that $DF=FE$.

## Solution

Let $O$ be the circumcenter. By the tangent-chord theorem and $MF\parallel AB$,
we have, using directed angles,
$$
\angle MBC=\angle BAC=\angle MFC.
$$
Thus $M,B,C,F$ lie on a circle. Since $OB\perp MB$ and $OC\perp MC$, this is
the circle with diameter $OM$. Hence $OF\perp MF$, and the perpendicular
from the center to the chord $DE$ bisects it. $\square$

## Formalization

Put $O=(0,0)$, $A=(-1,h)$, $B=(1,h)$, $C=(x,y)$ and $M=(s,t)$.
The tangent at $(x,y)$ has
equation $xX+yY=1+h^2$. We show that $F=(0,t)$.
-/

namespace Bariz.Turkey.Akdeniz2011.P1_4

variable {h x y s t : ℝ}

@[expose] public def circle (h x y : ℝ) : Prop := x ^ 2 + y ^ 2 = 1 + h ^ 2
@[expose] public def tangent (h x y s t : ℝ) : Prop := x * s + y * t = 1 + h ^ 2

lemma bisector (C : circle h x y) (off : y ≠ h)
    (atB : tangent h 1 h s t) (atC : tangent h x y s t)
    {f : ℝ} (onAC : (x + 1) * (t - h) = (y - h) * (f + 1)) :
    f = 0 := by
  unfold tangent at atB atC
  unfold circle at C
  have relation : (y - h * x) * t = (1 - x) * (1 + h ^ 2) := by
    linear_combination atC - x * atB
  have ne : y - h * x ≠ 0 := by
    intro he
    rw [he, zero_mul] at relation
    have hx := (mul_eq_zero.mp relation.symm).resolve_right
      (show 1 + h ^ 2 ≠ 0 by nlinarith [sq_nonneg h])
    rw [sub_eq_zero.mp hx |>.symm, mul_one] at he
    exact off (sub_eq_zero.mp he)
  have eq : (x + 1) * t = y + h * x := by
    apply mul_left_cancel₀ ne
    linear_combination (x + 1) * relation - C
  apply mul_left_cancel₀ (sub_ne_zero.mpr off)
  linarith

/-- All four points M, D, E, F are on the horizontal line of height t. -/
public theorem solution {d e f : ℝ} (C : circle h x y) (off : y ≠ h)
    (atB : tangent h 1 h s t) (atC : tangent h x y s t)
    (D : circle h d t) (E : circle h e t)
    (onAC : (x + 1) * (t - h) = (y - h) * (f + 1)) :
    |d - f| = |f - e| := by
  rw [bisector C off atB atC onAC, sub_zero, zero_sub, abs_neg]
  unfold circle at D E
  exact abs_eq_abs.mpr (sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith : d ^ 2 = e ^ 2))

end Bariz.Turkey.Akdeniz2011.P1_4
