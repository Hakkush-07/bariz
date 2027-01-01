module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Mathematical Olympiad 1993, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h116379p661109)

## Restatement

In a right triangle $ABC$ with $\angle B=90^\circ$, the incircle
with center $I$ touches $AB,BC,AC$ at $F,D,E$, respectively.
Let $L=CI\cap EF$ and $N=DL\cap AB$. Prove that $AI=ND$.

## Solution

Take the inradius as unit. Put $B=(0,0)$, $A=(1+a,0)$,
$C=(0,1+c)$, so $I=(1,1)$, $F=(1,0)$ and $D=(0,1)$.
Equal tangents give $AC=a+c$. Pythagoras then gives
$ac=1+a+c$.

Since both $A$ and $I$ are equidistant from $E,F$, we have
$AI\perp EF$. Thus $L=(u,v)$ satisfies
$$
v=a(u-1),\qquad v=1+c-cu.
$$
Consequently $u=1+1/(a+c)$ and $v=a/(a+c)$. The line $DL$
meets the horizontal axis at abscissa
$u/(1-v)=(1+a+c)/c=a$. Hence $ND^2=a^2+1=AI^2$. $\square$
-/

namespace Bariz.Turkey.MO1993.P2

public theorem solution {a c e f u v n : ℝ} (hc : 0 < c) (hf : 0 < f)
    (pyth : (1 + a) ^ 2 + (1 + c) ^ 2 = (a + c) ^ 2)
    (ie : (e - 1) ^ 2 + (f - 1) ^ 2 = 1) (ae : (e - 1 - a) ^ 2 + f ^ 2 = a ^ 2)
    (ef : (u - 1) * f = v * (e - 1)) (ci : v = 1 + c - c * u)
    (dl : u = n * (1 - v)) : (1 + a - 1) ^ 2 + 1 = n ^ 2 + 1 := by
  have prod : a * c = 1 + a + c := by linear_combination -pyth / 2
  have normal : f = a * (e - 1) := by linear_combination (ae - ie) / 2
  have line : v = a * (u - 1) := by
    apply mul_right_cancel₀ hf.ne'
    linear_combination -a * ef + v * normal
  have ux : (a + c) * u = 1 + a + c := by linear_combination ci - line
  have vy : (a + c) * v = a := by linear_combination (a + c) * line + a * ux
  have loc : n = a := by
    apply mul_left_cancel₀ hc.ne'
    linear_combination ux - (a + c) * dl + n * vy - prod
  rw [loc]
  ring

end Bariz.Turkey.MO1993.P2
