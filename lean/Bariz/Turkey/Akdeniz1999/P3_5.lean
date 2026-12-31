module

public import Mathlib.Analysis.InnerProductSpace.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Akdeniz University Mathematical Olympiad 1999, High School 3, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1192268p5820127)

## Restatement

Let $AB$ be a diameter of a circle, $C$ a point on the circle and $D$ a
point on segment $AB$ with $D\ne C$. Let $E$ be the foot of the perpendicular
from $C$ to $AB$ and $F$ the foot of the perpendicular from $A$ to the line
$CD$. Prove that
$$
DC\cdot FC=BD\cdot EA.
$$

## Solution

Take $A$ as origin and write $\overrightarrow{AD}=d\overrightarrow{AB}$,
where $0\le d\le1$. Since $AB$ is a diameter,
$$
\overrightarrow{AC}\cdot\overrightarrow{AB}=AC^2=AE\cdot AB.
$$
Now $\overrightarrow{AF}$ is perpendicular to $\overrightarrow{CD}$, so
$$
\begin{aligned}
FC\cdot DC
&=\left|\overrightarrow{AC}\cdot\overrightarrow{CD}\right|\\
&=\left|d\overrightarrow{AC}\cdot\overrightarrow{AB}-AC^2\right|\\
&=(1-d)AE\cdot AB=AE\cdot BD.
\end{aligned}
$$
$\square$
-/

namespace Bariz.Turkey.Akdeniz1999.P3_5

open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- With A at the origin, the equation of the circle with diameter AB
is ⟪C,C−B⟫ = 0. The same proof works for D anywhere on the line. -/
public theorem solution {B C D E F : V}
    (circle : ⟪C, C - B⟫ = 0)
    (onD : ∃ d : ℝ, D = d • B)
    (onE : ∃ e : ℝ, E = e • B) (footE : ⟪C - E, B⟫ = 0)
    (onF : ∃ t : ℝ, F - C = t • (D - C)) (footF : ⟪F, D - C⟫ = 0) :
    dist D C * dist F C = dist B D * dist E 0 := by
  obtain ⟨d, hd⟩ := onD
  obtain ⟨e, he⟩ := onE
  obtain ⟨t, ht⟩ := onF
  have proj : ⟪C, B⟫ = e * ‖B‖ ^ 2 := by
    rw [he, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at footE
    exact sub_eq_zero.mp footE
  have chord : ⟪C, C⟫ = e * ‖B‖ ^ 2 := by
    rw [inner_sub_right, proj] at circle
    exact sub_eq_zero.mp circle
  have along : t * ‖D - C‖ ^ 2 = (1 - d) * e * ‖B‖ ^ 2 := by
    calc
      _ = ⟪F - C, D - C⟫ := by rw [ht, real_inner_smul_left, real_inner_self_eq_norm_sq]
      _ = _ := by
        rw [inner_sub_left, footF, hd, inner_sub_right, real_inner_smul_right, proj, chord]
        ring
  have lengths := congrArg (abs : ℝ → ℝ) along
  rw [abs_mul, abs_mul, abs_mul, abs_sq, abs_sq] at lengths
  have bd : B - D = (1 - d) • B := by rw [hd, sub_smul, one_smul]
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, dist_zero_right, ht, bd, he,
    norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
  linarith

end Bariz.Turkey.Akdeniz1999.P3_5
