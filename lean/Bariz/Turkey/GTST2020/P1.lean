module

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey EGMO Team Selection Test 2020, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2001777p13994806)

## Restatement

Let $H$ be the orthocenter of a scalene acute triangle $ABC$.
Let $B_1,C_1$ be the feet of the altitudes from $B,C$, respectively.
If $M,N$ are the midpoints of $BC,B_1C_1$, respectively, prove that
$AH$ is tangent to $(MNH)$.

## Solution

Let $U$ be the midpoint of $AH$ and take $M$ as origin.
Both $B_1$ and $C_1$ lie on the circles with diameters $BC$ and $AH$.
Thus $M,N,U$ are collinear, since $B_1C_1$ is their common chord.

By the Pythagorean theorem,
$$
2U\cdot N=MU^2+MB_1^2-UB_1^2=MU^2+MB^2-UH^2.
$$
On the other hand, $AH\perp BC$ and $BH\perp AC$ give
$A\cdot H=MB^2$. As $U$ is the midpoint of $AH$,
$MU^2-UH^2=A\cdot H=MB^2$. Hence
$$
U\cdot N=MB^2.
$$
As $0<MB^2<MU^2$, we get that $N$ lies between $M$ and $U$.
Hence $UM\cdot UN=UM^2-U\cdot N=UH^2$. By the converse of the
tangent-secant theorem, $UH$ is tangent to $(MNH)$. $\square$
-/

namespace Bariz.Turkey.GTST2020.P1

/-- M=(0,0), B=(−1,0), C=(1,0), A=(a,b) and H=(a,h).
Write the ends of the common chord as (x±u,y±v), with midpoint N=(x,y). -/
public structure Figure (a b h x y u v : ℝ) : Prop where
  scalene : a ≠ 0
  acute : h < b
  altitude : a ^ 2 + b * h = 1
  distinct : u ≠ 0 ∨ v ≠ 0
  leftBC : (x + u) ^ 2 + (y + v) ^ 2 = 1
  rightBC : (x - u) ^ 2 + (y - v) ^ 2 = 1
  leftAH : (x + u - a) ^ 2 + (y + v - b) * (y + v - h) = 0
  rightAH : (x - u - a) ^ 2 + (y - v - b) * (y - v - h) = 0

/-- The center (z,h) of MNH lies on the horizontal line through H. -/
public theorem solution {a b h x y u v : ℝ} (f : Figure a b h x y u v) :
    a * y ≠ h * x ∧ ∃ z : ℝ, z ^ 2 + h ^ 2 = (z - a) ^ 2 ∧
      (x - z) ^ 2 + (y - h) ^ 2 = (z - a) ^ 2 := by
  have chord : x * u + y * v = 0 := by
    linear_combination (f.leftBC - f.rightBC) / 4
  have perp : 2 * a * u + (b + h) * v = 0 := by
    linear_combination (f.leftBC - f.rightBC - f.leftAH + f.rightAH) / 2
  have proj : 2 * a * x + (b + h) * y = 2 := by
    linear_combination (f.leftBC + f.rightBC - f.leftAH - f.rightAH) / 2 + f.altitude
  have line : 2 * a * y = (b + h) * x := by
    rcases f.distinct with hu | hv
    · apply mul_left_cancel₀ hu
      linear_combination y * perp - (b + h) * chord
    · apply mul_left_cancel₀ hv
      linear_combination 2 * a * chord - x * perp
  have noncol : a * y ≠ h * x := by
    intro eq
    have hx : x = 0 := by
      apply mul_left_cancel₀ (sub_pos.mpr f.acute).ne'
      linear_combination 2 * eq - line
    have hy : y = 0 := by
      apply mul_left_cancel₀ f.scalene
      rw [eq, hx, mul_zero, mul_zero]
    rw [hx, hy] at proj
    norm_num at proj
  refine ⟨noncol, ?_⟩
  let z := (a ^ 2 - h ^ 2) / (2 * a)
  have hz : z * (2 * a) = a ^ 2 - h ^ 2 :=
    div_mul_cancel₀ _ (mul_ne_zero (by norm_num) f.scalene)
  have radial : a * (x ^ 2 + y ^ 2) = x := by
    linear_combination (x * proj + y * line) / 2
  refine ⟨z, by linear_combination hz, ?_⟩
  apply mul_left_cancel₀ f.scalene
  linear_combination radial - h * line - x * f.altitude + (a - x) * hz

end Bariz.Turkey.GTST2020.P1
