module

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Akdeniz University Mathematical Olympiad 1997, High School 2, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1191680p5815321)

## Restatement

A line divides a triangle into two parts of equal area and equal perimeter.
Prove that the line passes through the incenter of the triangle.

## Solution

Let the line meet $AB$ and $AC$ at $D$ and $E$, respectively.
Write $a=BC$, $b=CA$, $c=AB$, and put $u=AD/c$, $v=AE/b$.
The area and perimeter conditions give
$$
2uv=1,\qquad 2(cu+bv)=a+b+c.
$$
Indeed, the two perimeters have the common term $DE$.

Take $A$ as origin and $\overrightarrow{AB},\overrightarrow{AC}$ as basis.
The line through $D=(u,0)$ and $E=(0,v)$ has equation $vx+uy=uv$.
The incenter $I$ has coordinates
$$
(x,y)=\left(\frac{b}{a+b+c},\frac{c}{a+b+c}\right),
$$
since $[IBC]:[ICA]:[IAB]=a:b:c$, the three altitudes from $I$ all being
equal to the inradius.
Thus $vx+uy=(bv+cu)/(a+b+c)=1/2=uv$, as desired. $\square$
-/

namespace Bariz.Turkey.Akdeniz1997.P2_5

/-- A is the origin and the basis is AB, AC. -/
public structure Point where
  x : ℝ
  y : ℝ

@[expose] public noncomputable def incenter (a b c : ℝ) : Point :=
  ⟨b / (a + b + c), c / (a + b + c)⟩

@[expose] public def collinear (D E I : Point) : Prop :=
  (E.x - D.x) * (I.y - D.y) = (E.y - D.y) * (I.x - D.x)

public theorem solution {a b c u v d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (area : u * v = 1 - u * v)
    (perimeter : c * u + b * v + d = c * (1 - u) + a + b * (1 - v) + d) :
    collinear ⟨u, 0⟩ ⟨0, v⟩ (incenter a b c) := by
  have h : (a + b + c) * (u * v) = c * u + b * v := by
    linear_combination (a + b + c) / 2 * area - perimeter / 2
  dsimp [collinear, incenter]
  have pos := add_pos (add_pos ha hb) hc
  field_simp
  linarith

end Bariz.Turkey.Akdeniz1997.P2_5
