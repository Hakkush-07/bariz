module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Akdeniz University Mathematical Olympiad 2011, High School 1, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1192100p5818963)

## Restatement

Let $x,y\ge2$ be real numbers. Prove that
$$
x\left(\frac{4x}{y-1}+\frac1{2y+x}\right)+
y\left(\frac{y}{6x-9}+\frac1{2x+y}\right)>\frac{26}3.
$$

## Solution

By completing squares,
$$
\frac{4x^2}{y-1}\ge4x-(y-1),\qquad
\frac{y^2}{6x-9}\ge y-\frac{6x-9}4.
$$
Their sum is at least $\frac52x+\frac{13}4\ge\frac{33}4>8$.
For the remaining two terms we have
$$
\frac{x}{2y+x}+\frac{y}{2x+y}-\frac23=
\frac{2(x-y)^2}{3(2y+x)(2x+y)}\ge0,
$$
which finishes the proof. $\square$
-/

namespace Bariz.Turkey.Akdeniz2011.P1_3

public theorem solution {x y : ℝ} (hx : 2 ≤ x) (hy : 2 ≤ y) :
    26 / 3 < x * (4 * x / (y - 1) + 1 / (2 * y + x)) +
      y * (y / (6 * x - 9) + 1 / (2 * x + y)) := by
  have first : 4 * x - (y - 1) ≤ x * (4 * x / (y - 1)) := by
    rw [← mul_div_assoc, le_div_iff₀ (by linarith : 0 < y - 1)]
    linarith [sq_nonneg (2 * x - (y - 1))]
  have second : y - (6 * x - 9) / 4 ≤ y * (y / (6 * x - 9)) := by
    rw [← mul_div_assoc, le_div_iff₀ (by linarith : 0 < 6 * x - 9)]
    linarith [sq_nonneg (2 * y - (6 * x - 9))]
  have rest : 2 / 3 ≤ x * (1 / (2 * y + x)) + y * (1 / (2 * x + y)) := by
    have px : 0 < 2 * y + x := by linarith
    have py : 0 < 2 * x + y := by linarith
    field_simp
    linarith [sq_nonneg (x - y)]
  linarith

end Bariz.Turkey.Akdeniz2011.P1_3
