module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Turkey Junior Mathematical Olympiad 2008, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h517360p2910522)

## Restatement

In right triangle $ABC$ with $\angle ACB=90^\circ$, let $D$ be the incenter
and let $N=AD\cap BC$. Given $CA+AD=CB$ and $CN=2$, find $NB$.

## Solution

Put $CA=a$, $CB=b$, $AB=c$. With $C=(0,0)$, $A=(a,0)$ and $B=(0,b)$,
the incenter is $D=(r,r)$ where $2r=a+b-c$. Hence
$$
2(b-a)^2=2AD^2=2(a-r)^2+2r^2=a^2+(b-c)^2.
$$
Using $c^2=a^2+b^2$, this reduces to $2b(c-2a)=0$. Thus $c=2a$.
By the angle bisector theorem $NB=CN\cdot c/a=4$. $\square$
-/

namespace Bariz.Turkey.JMO2008.P1

/-- The ray AD passes through (0,2) and D=(r,r). -/
public theorem solution {a b c r x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (pyth : c ^ 2 = a ^ 2 + b ^ 2) (inradius : 2 * r = a + b - c)
    (length : (b - a) ^ 2 = (a - r) ^ 2 + r ^ 2)
    (line : 2 * (a - r) = a * r) (side : b = 2 + x) : x = 4 := by
  have ratio : c = 2 * a := by
    apply mul_left_cancel₀ (show 2 * b ≠ 0 by positivity)
    linear_combination 2 * length + pyth + (2 * r - a + b - c) * inradius
  have base : b ^ 2 = 3 * a ^ 2 := by rw [ratio] at pyth; linarith
  have eq : (a + 2) * b = a * (a + 6) := by
    rw [ratio] at inradius
    linear_combination -2 * line - (a + 2) * inradius
  have prod : (a + 6) * b = 3 * a * (a + 2) := by
    apply mul_left_cancel₀ ha.ne'
    linear_combination (a + 2) * base - b * eq
  have six : b = 6 := mul_left_cancel₀ hb.ne' (by linarith only [prod, eq, base])
  linarith

end Bariz.Turkey.JMO2008.P1
