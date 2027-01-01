module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Junior Mathematical Olympiad 2004, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h517347p2910502)

## Restatement

The internal bisectors of $\angle A$ and $\angle C$ of triangle $ABC$
meet $BC$ and $AB$ at $D$ and $E$, respectively. Let $K,M$ be the feet
of the perpendiculars from $B$ to $AD,CE$, respectively. If $BK=BM$,
prove that $ABC$ is isosceles.

## Solution

Write $a=BC$, $b=CA$, $c=AB$ and $s=(a+b+c)/2$. We have
$$
BK^2=c^2\sin^2\frac A2=\frac{c(s-b)(s-c)}{b},\qquad
BM^2=a^2\sin^2\frac C2=\frac{a(s-a)(s-b)}{b}.
$$
Canceling the common factor gives $c(s-c)=a(s-a)$, or
$(a-c)(a+c-s)=0$. Since $a+c>s$, we get $a=c$. $\square$

## Formalization

Use $A=(0,0),C=(b,0),B=(x,y)$. At $A$ the angle bisector has direction
$(c+x,y)$, the sum of the unit directions scaled by $c$. At $C$ we use
the same calculation in coordinates pointing towards $A$.
-/

namespace Bariz.Turkey.JMO2004.P1

/-- Squared distance from B to the bisector, by perpendicular projection. -/
private lemma foot {x y c t k : ℝ} (hy : 0 < y) (side : x ^ 2 + y ^ 2 = c ^ 2)
    (perp : (x - t * (c + x)) * (c + x) + (y - t * y) * y = 0)
    (length : k ^ 2 = (x - t * (c + x)) ^ 2 + (y - t * y) ^ 2) :
    2 * k ^ 2 = c * (c - x) := by
  have half : t = 1 / 2 := by
    apply mul_right_cancel₀ (show (c + x) ^ 2 + y ^ 2 ≠ 0 by positivity)
    linear_combination -perp + side / 2
  rw [half] at length
  linear_combination 2 * length + side / 2

public theorem solution {a b c x y t u k m : ℝ} (hy : 0 < y)
    (triangle : b < a + c) (ab : x ^ 2 + y ^ 2 = c ^ 2)
    (cb : (b - x) ^ 2 + y ^ 2 = a ^ 2)
    (ak : (x - t * (c + x)) * (c + x) + (y - t * y) * y = 0)
    (bk : k ^ 2 = (x - t * (c + x)) ^ 2 + (y - t * y) ^ 2)
    (cm : (b - x - u * (a + (b - x))) * (a + (b - x)) + (y - u * y) * y = 0)
    (bm : m ^ 2 = (b - x - u * (a + (b - x))) ^ 2 + (y - u * y) ^ 2)
    (equal : k = m) : a = c := by
  subst m
  have ka := foot hy ab ak bk
  have mc := foot hy cb cm bm
  apply mul_right_cancel₀ (show (a + c - b) ^ 2 ≠ 0 from pow_ne_zero _ (sub_pos.mpr triangle).ne')
  linear_combination 2 * b * (mc - ka) + (a + c) * (ab - cb)

end Bariz.Turkey.JMO2004.P1
