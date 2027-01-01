module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 1998, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h449171p2527937)

## Restatement

In triangle $ABC$, the circle through $C$ tangent to $AB$ at $A$
and the circle through $B$ tangent to $AC$ at $A$ have different
radii and meet again at $D$. Choose $E$ beyond $B$ on the ray $AB$
with $BE=AB$. The circumcircle of $ADE$ meets the ray $CA$ again
at $F$. Prove that $AF=AC$.

## Solution

Use oblique coordinates at $A$ with unit axes along $AB$ and $AC$.
Write $B=(b,0)$, $C=(0,c)$ and
$Q(x,y)=x^2+2xy\cos A+y^2$. Every circle through $A$ has
equation $Q(x,y)=ux+vy$, whose tangent at $A$ is $ux+vy=0$.
The first two circles therefore have equations $Q=cy$ and $Q=bx$.

Write $F=(0,f)$, allowing a signed coordinate. Since $E=(2b,0)$,
the third circle has equation $Q=2bx+fy$. At $D=(x,y)$ we obtain
$cy=bx=2bx+fy$, so $(c+f)y=0$. But $cy=AD^2>0$ and hence
$f=-c$. Thus $AF=AC$. $\square$
-/

namespace Bariz.Turkey.TST1998.P5

public theorem solution {b c x y f s : ℝ} (hc : 0 < c) (distinct : 0 < s)
    (first : s = c * y) (second : s = b * x) (third : s = 2 * b * x + f * y) :
    |f| = c := by
  have hy : y ≠ 0 := right_ne_zero_of_mul (first ▸ distinct : 0 < c * y).ne'
  have hf : f = -c := by
    apply mul_right_cancel₀ hy
    linear_combination -first + 2 * second - third
  rw [hf, abs_neg, abs_of_pos hc]

end Bariz.Turkey.TST1998.P5
