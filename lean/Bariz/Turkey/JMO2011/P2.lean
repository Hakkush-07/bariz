module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey Junior Mathematical Olympiad 2011, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h487004p2728809)

## Restatement

In triangle $ABC$ with $AB=AC$, let $D$ be the midpoint of $BC$ and
$E$ the foot of the perpendicular from $D$ to $AC$. The line $BE$
meets the circumcircle of $ABD$ again at $F$. Let $G=DE\cap AF$.
Prove that $DG=GE$.

## Solution

Take $D=(0,0)$, $B=(-1,0)$, $C=(1,0)$ and $A=(0,a)$. Write $E=(x,y)$.
Then $y=a(1-x)$ and $x=ay$, so $x^2+y^2=x$.

Write $F=(t(x+1)-1,ty)$. Substituting in the equation
$X^2+Y^2+X-aY=0$ of the circumcircle of $ABD$ gives
$$
t\big((x+1)^2+y^2\big)=1+x+ay,
$$
since $t\ne0$. Thus $t(1+3x)=1+2x$. Now
$$
x(ty-a)-(y-2a)\big(t(x+1)-1\big)
=a\big(t(1+3x)-(1+2x)\big)=0.
$$
Hence the midpoint $(x/2,y/2)$ of $DE$ lies on $AF$ and is
therefore $G$. $\square$
-/

namespace Bariz.Turkey.JMO2011.P2

/-- F is B + t(E-B) and G is kE. -/
public theorem solution {a x y t k : ℝ} (ha : 0 < a)
    (ac : y = a * (1 - x)) (perp : x = a * y) (ht : t ≠ 0)
    (circle : (t * (x + 1) - 1) ^ 2 + (t * y) ^ 2 + (t * (x + 1) - 1) - a * (t * y) = 0)
    (af : k * x * (t * y - a) = (k * y - a) * (t * (x + 1) - 1)) :
    k = 1 / 2 := by
  have nx : x ≠ 0 := by
    intro h
    rw [h, sub_zero, mul_one] at ac
    rw [h, ac] at perp
    exact (mul_pos ha ha).ne perp
  have foot : x ^ 2 + y ^ 2 = x := by
    linear_combination y * ac + (x - 1) * perp
  have step : t * (1 + 3 * x) = 1 + 2 * x := by
    apply mul_left_cancel₀ ht
    linear_combination circle - t ^ 2 * foot - t * perp
  have mid : x * (t * y - a) = (y - 2 * a) * (t * (x + 1) - 1) := by
    linear_combination a * step + (1 - t) * ac
  have nz : t * (x + 1) - 1 ≠ 0 := by
    intro eq
    apply (mul_pos (by norm_num : (0 : ℝ) < 2) (sq_pos_of_ne_zero nx)).ne'
    linear_combination (1 + 3 * x) * eq - (x + 1) * step
  apply mul_left_cancel₀ (mul_ne_zero ha.ne' nz)
  linear_combination (k * mid - af) / 2

end Bariz.Turkey.JMO2011.P2
