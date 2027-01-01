module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Mathematical Olympiad 1995, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h112712p640343)

## Restatement

In triangle $ABC$ with $AB\ne AC$, the internal and external
bisectors of angle $A$ meet the line $BC$ at $D,E$, respectively.
From a point $F$ on the circle with diameter $DE$, drop perpendiculars
to $BC,CA,AB$ with feet $K,L,M$, respectively. Prove that $KL=KM$.

## Solution

Put $AB=a$, $AC=b$ and use coordinates $B=(0,0)$, $C=(c,0)$,
$A=(p,h)$, $F=(x,y)$. The directed coordinates $d,e$ of $D,E$
satisfy $(a+b)d=(a-b)e=ac$ by the angle bisector theorem.
Multiplying $(x-d)(x-e)+y^2=0$ by $(a+b)(a-b)$ gives
$$
a^2((x-c)^2+y^2)=b^2(x^2+y^2),
$$
or $a\cdot FC=b\cdot FB$.

The projections onto the two lines through $B$ are separated by
$FB\sin B$, since they lie on the circle of diameter $FB$.
Likewise the feet on the lines through $C$ are separated by
$FC\sin C$. Thus $KM=h\cdot FB/a=h\cdot FC/b=KL$. $\square$

## Formalization

Write $M=t(p,h)$ and $L=C+u(p-c,h)$. We verify the projection
formula by the dot product, including cases where feet coincide.
-/

namespace Bariz.Turkey.MO1995.P4

private lemma pedal {p h x y a t : ℝ} (len : a ^ 2 = p ^ 2 + h ^ 2)
    (foot : t * a ^ 2 = x * p + y * h) :
    a ^ 2 * ((t * p - x) ^ 2 + (t * h) ^ 2) = h ^ 2 * (x ^ 2 + y ^ 2) := by
  linear_combination (x ^ 2 - t ^ 2 * a ^ 2) * len + (t * a ^ 2 - x * p + y * h) * foot

public theorem solution {a b c d e p h x y t u : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ab : a ^ 2 = p ^ 2 + h ^ 2) (ac : b ^ 2 = (p - c) ^ 2 + h ^ 2)
    (int : (a + b) * d = a * c) (ext : (a - b) * e = a * c)
    (circ : (x - d) * (x - e) + y ^ 2 = 0)
    (fm : t * a ^ 2 = x * p + y * h) (fl : u * b ^ 2 = (x - c) * (p - c) + y * h) :
    (u * (p - c) - (x - c)) ^ 2 + (u * h) ^ 2 = (t * p - x) ^ 2 + (t * h) ^ 2 := by
  have ratio : a ^ 2 * ((x - c) ^ 2 + y ^ 2) = b ^ 2 * (x ^ 2 + y ^ 2) := by
    linear_combination (a + b) * (a - b) * circ + (a - b) * (x - e) * int +
      ((a + b) * x - a * c) * ext
  apply mul_left_cancel₀ (show 0 < a ^ 2 * b ^ 2 by positivity).ne'
  linear_combination a ^ 2 * pedal ac fl - b ^ 2 * pedal ab fm + h ^ 2 * ratio

end Bariz.Turkey.MO1995.P4
