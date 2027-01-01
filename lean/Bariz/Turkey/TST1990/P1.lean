module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 1990, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h553545p3215937)

## Restatement

Three circles $k_1,k_2,k_3$ lie on the same side of a line $d$ and
touch it at distinct points $A,B,C$, respectively. Their radii are
$a,b,c$, with $a>c>b$, and $k_2$ is tangent to both $k_1$ and $k_3$.
The other tangent to $k_3$ parallel to $d$ touches it at $E$ and
meets $k_1$ at $D$. The perpendicular to $d$ at $A$ meets the line
$EB$ at $F$. Prove that $AD=AF$.

## Solution

Take $A=(0,0)$, $B=(x,0)$ and $C=(x+y,0)$, so $E=(x+y,2c)$.
The distances between the centers of the tangent pairs give
$$
x^2=(a+b)^2-(a-b)^2=4ab,\qquad
y^2=(b+c)^2-(b-c)^2=4bc.
$$
Write $F=(0,f)$. Collinearity gives $yf=-2cx$, so
$AF^2=4c^2x^2/y^2=4ac$. On the other hand, $D=(z,2c)$ lies on
the circle with center $(0,a)$ and radius $a$. Thus
$$
AD^2=z^2+4c^2=a^2-(2c-a)^2+4c^2=4ac=AF^2.
$$
This works for either choice of $D$. $\square$
-/

namespace Bariz.Turkey.TST1990.P1

public theorem solution {a b c x y z f : ℝ} (hb : 0 < b) (hc : 0 < c)
    (first : x ^ 2 + (a - b) ^ 2 = (a + b) ^ 2)
    (second : y ^ 2 + (b - c) ^ 2 = (b + c) ^ 2)
    (onD : z ^ 2 + (2 * c - a) ^ 2 = a ^ 2) (line : y * f = -2 * c * x) :
    Real.sqrt (z ^ 2 + (2 * c) ^ 2) = |f| := by
  have hx : x ^ 2 = 4 * a * b := by linear_combination first
  have hy : y ^ 2 = 4 * b * c := by linear_combination second
  have hf : f ^ 2 = 4 * a * c := by
    apply mul_left_cancel₀ (show y ^ 2 ≠ 0 by rw [hy]; positivity)
    calc
      y ^ 2 * f ^ 2 = (-2 * c * x) ^ 2 := by rw [← mul_pow, line]
      _ = y ^ 2 * (4 * a * c) := by rw [mul_pow, hx, hy]; ring
  rw [show z ^ 2 + (2 * c) ^ 2 = f ^ 2 by linear_combination onD - hf,
    Real.sqrt_sq_eq_abs]

end Bariz.Turkey.TST1990.P1
