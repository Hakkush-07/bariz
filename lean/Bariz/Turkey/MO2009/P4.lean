module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Mathematical Olympiad 2009, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h364545p2003334)

## Restatement

Let $H$ be the orthocenter of an acute triangle $ABC$, and
$A_1,B_1,C_1$ the feet of the altitudes from $A,B,C$ respectively.
Let $K$ be a point on the open minor arc $AB_1$ of the circle with
diameter $AB$ such that $\angle HKB=\angle C_1KB$. Put $L=KB\cap CC_1$.
A point $M$ on segment $AA_1$ satisfies $CM=CL$. The circle with center
$B$ and radius $BM$ meets line $CC_1$ at $P,Q$. Prove that $A,K,P,Q$
are concyclic.

## Solution

Take $C_1=(0,0)$, $A=(-a,0)$, $B=(b,0)$, $C=(0,c)$, $H=(0,h)$ and
$L=(0,l)$. We have $ch=ab$. Write $K=(x,y)$. The minor arc condition
gives $x<0$, since the foot $B_1$ lies between $A$ and $C$.
As $K$ lies on the circle with diameter $AB$ and on $BL$,
$$
x=\frac{b(l^2-ab)}{b^2+l^2},\qquad
y=\frac{b(a+b)l}{b^2+l^2}.
$$
The angle bisector theorem gives $l^2 KH^2=(h-l)^2 KC_1^2$.
Substituting the coordinates and simplifying yields
$$
(ab-l^2)\big(2abl-h(ab+l^2)\big)=0.
$$
Since $x<0$, we obtain $2cl=ab+l^2$, so $CM^2=CL^2=c^2-ab$.

Finally, $AM\perp BC$ gives $BM^2-CM^2=AB^2-AC^2$, whence
$BM^2=b^2+ab$. Thus $C_1P^2=C_1Q^2=ab$, placing both $P,Q$ on the
circle with diameter $AB$. $\square$
-/

namespace Bariz.Turkey.MO2009.P4

private lemma height {a b c h l x y : ℝ} (hb : 0 < b)
    (hh : 0 < h) (hc : c * h = a * b) (hx : x < 0)
    (line : b * y = l * (b - x)) (circle : x ^ 2 + y ^ 2 = (b - a) * x + a * b)
    (bisect : l ^ 2 * (x ^ 2 + (y - h) ^ 2) = (h - l) ^ 2 * (x ^ 2 + y ^ 2)) :
    (c - l) ^ 2 = c ^ 2 - a * b := by
  have xpos : (b ^ 2 + l ^ 2) * x = b * (l ^ 2 - a * b) := by
    apply mul_left_cancel₀ (show b - x ≠ 0 by linarith)
    linear_combination (b * y + l * (b - x)) * line - b ^ 2 * circle
  have ypos : (b ^ 2 + l ^ 2) * y = b * (a + b) * l := by
    apply mul_left_cancel₀ hb.ne'
    linear_combination (b ^ 2 + l ^ 2) * line - l * xpos
  have len : (b ^ 2 + l ^ 2) * (x ^ 2 + y ^ 2) = b ^ 2 * (a ^ 2 + l ^ 2) := by
    linear_combination (b ^ 2 + l ^ 2) * circle + (b - a) * xpos
  have diff : a * b - l ^ 2 ≠ 0 := by
    intro eq
    have pos : 0 < b ^ 2 + l ^ 2 := by positivity
    apply (mul_ne_zero pos.ne' hx.ne)
    linear_combination xpos - b * eq
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero diff hh.ne') hh.ne')
  linear_combination -(b ^ 2 + l ^ 2) * bisect + h * (2 * l - h) * len -
    2 * l ^ 2 * h * ypos - 2 * l * h * (a * b - l ^ 2) * hc

public theorem solution {a b c h l x y u v p q : ℝ} (hb : 0 < b)
    (hh : 0 < h) (hc : c * h = a * b) (hx : x < 0)
    (line : b * y = l * (b - x)) (circle : x ^ 2 + y ^ 2 = (b - a) * x + a * b)
    (bisect : l ^ 2 * (x ^ 2 + (y - h) ^ 2) = (h - l) ^ 2 * (x ^ 2 + y ^ 2))
    (alt : c * v = b * (u + a)) (cm : u ^ 2 + (v - c) ^ 2 = (c - l) ^ 2)
    (bp : b ^ 2 + p ^ 2 = (u - b) ^ 2 + v ^ 2) (bq : b ^ 2 + q ^ 2 = (u - b) ^ 2 + v ^ 2) :
    p ^ 2 = a * b ∧ q ^ 2 = a * b := by
  have hl := height hb hh hc hx line circle bisect
  constructor
  · linear_combination bp + cm + hl + 2 * alt
  · linear_combination bq + cm + hl + 2 * alt

end Bariz.Turkey.MO2009.P4
