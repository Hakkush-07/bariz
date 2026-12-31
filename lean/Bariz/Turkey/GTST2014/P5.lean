module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Turkey EGMO Team Selection Test 2014, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1285623p6777105)

## Restatement

Let $ABC$ be a triangle with circumcircle $\omega$. A circle outside
the triangle touches side $BC$ at $A_1$ and is internally tangent to
$\omega$ at $A_2$. Define $B_1,B_2,C_1,C_2$ cyclically. Prove that
if $AA_1,BB_1,CC_1$ are concurrent, then so are $AA_2,BB_2,CC_2$.

## Solution

Take the circumradius to be $1$ and write $O$ for the circumcenter.
Let $M,r$ be the center and radius of the circle touching $BC$.
Since $M$ divides $A_2O$ in the ratio $r:(1-r)$,
$$
BA_1^2=BM^2-r^2=(1-r)BA_2^2.
$$
Indeed, take $O=(0,0)$, $A_2=(1,0)$ and $B=(u,v)$. The last equality
just says $(u-1+r)^2+v^2-r^2=2(1-r)(1-u)$.
Likewise $CA_1^2=(1-r)CA_2^2$, so
$$
\frac{BA_2}{CA_2}=\frac{BA_1}{CA_1}.
$$

Put $a=BC$, $b=CA$, $c=AB$. Write $(X:Y:Z)$ for the barycentric
coordinates of the common point of $AA_1,BB_1,CC_1$. As $BA_1/CA_1=Z/Y$
and $A_2$ lies on the arc $BC$ opposite $A$, we get
$$
\frac{[ABA_2]}{[ACA_2]}
=\frac{AB\cdot BA_2}{AC\cdot CA_2}=\frac{cZ}{bY},
$$
using the area formula with the common circumradius. Thus $AA_2$
passes through $(aX:bY:cZ)$. The same holds for $BB_2$ and $CC_2$.
$\square$
-/

namespace Bariz.Turkey.GTST2014.P5

/-- In coordinates with O=(0,0), A₂=(1,0), take A=(x,y). Here (u,v) is B or C,
d is its distance to A₁, l its distance to A and s twice the area with A,A₂. -/
public structure Chord (x y r d l s : ℝ) where
  u : ℝ
  v : ℝ
  circle : u ^ 2 + v ^ 2 = 1
  side : l ^ 2 = (x - u) ^ 2 + (y - v) ^ 2
  tangent : (u - 1 + r) ^ 2 + v ^ 2 = d ^ 2 + r ^ 2
  area : s = |(1 - x) * (v - y) + y * (u - x)|

private lemma areaFormula {x y r d l s : ℝ} (ha : x ^ 2 + y ^ 2 = 1)
    (h : Chord x y r d l s) : 2 * (1 - r) * s ^ 2 = (1 - x) * l ^ 2 * d ^ 2 := by
  obtain ⟨u, v, circle, side, tangent, area⟩ := h
  have chord : d ^ 2 = 2 * (1 - r) * (1 - u) := by
    linear_combination circle - tangent
  have length : l ^ 2 = 2 * (1 - x * u - y * v) := by
    linear_combination side + circle + ha
  rw [area, sq_abs, length, chord]
  linear_combination 2 * (1 - r) * ((1 - x) ^ 2 * circle + (1 - u) ^ 2 * ha)

/-- The data for one of the three tangent circles. -/
public structure Contact (b c d e s t : ℝ) where
  x : ℝ
  y : ℝ
  r : ℝ
  circle : x ^ 2 + y ^ 2 = 1
  small : r < 1
  first : Chord x y r d c s
  second : Chord x y r e b t

private lemma line {b c d e s t Y Z : ℝ} (h : Contact b c d e s t)
    (hb : 0 < b) (hc : 0 < c) (hy : 0 < Y) (hz : 0 < Z) (ratio : d * Y = e * Z) :
    s * (b * Y) = t * (c * Z) := by
  have hs : 0 ≤ s := h.first.area.symm ▸ abs_nonneg _
  have ht : 0 ≤ t := h.second.area.symm ▸ abs_nonneg _
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  apply mul_left_cancel₀ (mul_pos zero_lt_two (sub_pos.mpr h.small)).ne'
  rw [mul_pow s, mul_pow t, ← mul_assoc, ← mul_assoc,
    areaFormula h.circle h.first, areaFormula h.circle h.second]
  linear_combination (1 - h.x) * b ^ 2 * c ^ 2 * (d * Y + e * Z) * ratio

/-- For each vertex d,e denote the two lengths along the opposite side
and s,t the two doubled areas, in cyclic order. Both points are given
by positive homogeneous barycentric coordinates. -/
public theorem solution {a b c d e f g h i s t u v w z : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (A : Contact b c d e s t) (B : Contact c a f g u v) (C : Contact a b h i w z)
    (meet : ∃ X Y Z : ℝ, 0 < X ∧ 0 < Y ∧ 0 < Z ∧
      d * Y = e * Z ∧ f * Z = g * X ∧ h * X = i * Y) :
    ∃ X Y Z : ℝ, 0 < X ∧ 0 < Y ∧ 0 < Z ∧
      s * Y = t * Z ∧ u * Z = v * X ∧ w * X = z * Y := by
  obtain ⟨X, Y, Z, hx, hy, hz, hA, hB, hC⟩ := meet
  exact ⟨a * X, b * Y, c * Z, mul_pos ha hx, mul_pos hb hy, mul_pos hc hz,
    line A hb hc hy hz hA, line B hc ha hz hx hB, line C ha hb hx hy hC⟩

end Bariz.Turkey.GTST2014.P5
