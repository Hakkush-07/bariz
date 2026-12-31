module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Junior Mathematical Olympiad 2013, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h564840p3302630)

## Restatement

In a triangle $ABC$ with $AC>AB$, a circle touches the sides $AB,AC$
at $D,E$, respectively, and intersects the circumcircle of $ABC$ at
$K,L$. Take $X$ on $AB$ and $Y$ on $AC$ such that
$$
\frac{AX}{AB}=\frac{CE}{BD+CE},\qquad
\frac{AY}{AC}=\frac{BD}{BD+CE}.
$$
Prove that $XY,BC,KL$ are concurrent.

## Solution

Write $u=BD$ and $v=CE$. Since $AD=AE$, we have $v>u$.
Use $A$ as the origin and $\overrightarrow{AB},\overrightarrow{AC}$
as the basis. Now $BC$ has equation $x+y=1$, while $XY$ has equation
$ux+vy=uv/(u+v)$. They meet at
$$
T=\left(\frac{v^2}{v^2-u^2},\frac{-u^2}{v^2-u^2}\right).
$$

Subtract the power of a point with respect to $(ABC)$ from its power
with respect to the other circle. The quadratic terms cancel, so the
difference is an affine function. It takes the values $u^2,v^2$ at $B,C$,
respectively. Its value at $T$ is therefore
$$
\frac{v^2}{v^2-u^2}u^2-\frac{u^2}{v^2-u^2}v^2=0.
$$
Since this function is nonconstant and vanishes at $K,L$, its zero set
is precisely $KL$. Thus $T$ also lies on $KL$. $\square$
-/

namespace Bariz.Turkey.JMO2013.P3

/-- Three points on the same nonconstant affine level are collinear. -/
private lemma onLine {a b c p q r s x y : ℝ} (hne : a ≠ b)
    (hp : a * p + b * q + c = 0) (hr : a * r + b * s + c = 0)
    (hx : a * x + b * y + c = 0) : (x - p) * (s - q) = (y - q) * (r - p) := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
  linear_combination (r + s - p - q) * (hx - hp) - (x + y - p - q) * (hr - hp)

/-- X=(f,0), Y=(0,g), K=(p,q), L=(r,s). The affine power difference
has coefficients a,b,c and is evaluated at B,C,K,L. -/
public theorem solution {u v f g a b c p q r s : ℝ} (hu : 0 ≤ u) (hv : u < v)
    (hX : (u + v) * f = v) (hY : (u + v) * g = u)
    (hB : a + c = u ^ 2) (hC : b + c = v ^ 2)
    (hK : a * p + b * q + c = 0) (hL : a * r + b * s + c = 0) :
    ∃ x y : ℝ, x + y = 1 ∧ g * x + f * y = f * g ∧
      (x - p) * (s - q) = (y - q) * (r - p) := by
  have h : u ^ 2 < v ^ 2 := by nlinarith
  have hd : v ^ 2 - u ^ 2 ≠ 0 := by linarith
  have ht : u + v ≠ 0 := by linarith
  refine ⟨v ^ 2 / (v ^ 2 - u ^ 2), -u ^ 2 / (v ^ 2 - u ^ 2), ?_, ?_, ?_⟩
  · field_simp
    ring
  · rw [show f = v / (u + v) from (eq_div_iff ht).mpr (by linarith),
      show g = u / (u + v) from (eq_div_iff ht).mpr (by linarith)]
    field_simp
    ring
  · apply onLine (by linarith : a ≠ b) hK hL
    field_simp
    linear_combination v ^ 2 * hB - u ^ 2 * hC

end Bariz.Turkey.JMO2013.P3
