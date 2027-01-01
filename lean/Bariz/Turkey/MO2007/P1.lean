module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Mathematical Olympiad 2007, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h433620p2450210)

## Restatement

In an acute triangle $ABC$, the circle with diameter $AC$ meets
$AB$ again at $K$ and $BC$ again at $L$. The circumcircle of $ABC$
meets $CK$ again at $F$ and $AL$ again at $D$. A point $E$ lies
on the open minor arc $AC$ of the circumcircle and $N=BE\cap AC$.
If
$$
AF^2+BD^2+CE^2=AE^2+CD^2+BF^2,
$$
prove that $\angle KNB=\angle BNL$.

## Solution

Since $CK\perp AB$ and $AL\perp BC$, we have
$$
AF^2-BF^2=AC^2-BC^2,\quad BD^2-CD^2=AB^2-AC^2.
$$
Indeed, the difference of squared distances from two points is constant
along each line perpendicular to the line joining them. The hypothesis
therefore gives $AE^2-CE^2=AB^2-BC^2$, so $BE\perp AC$.

The two right angles at $K,N$ give that $B,K,C,N$ are concyclic, and similarly for
$B,L,A,N$. Hence
$$
\angle KNB=\angle KCB=90^\circ-\angle ABC
=\angle BAL=\angle BNL.
$$
$\square$

## Formalization

Use $A=(-a,0)$, $B=(0,b)$, $C=(c,0)$ and $E=(x,y)$.
The parameters $u,v$ give $K=A+u(B-A)$ and $L=C+v(B-C)$.
Once $x=0$, the two angles have equal tangents.
-/

namespace Bariz.Turkey.MO2007.P1

@[expose] public def sq (x y : ℝ) : ℝ := x ^ 2 + y ^ 2

public theorem solution {a b c x y d e f g u v : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hu : 0 < u) (hv : 0 < v)
    (cf : a * (f - c) + b * g = 0) (ad : c * (d + a) - b * e = 0)
    (ck : a * (a * (u - 1) - c) + b * (b * u) = 0)
    (al : c * (c * (1 - v) + a) - b * (b * v) = 0)
    (given : sq (f + a) g + sq d (e - b) + sq (x - c) y =
      sq (x + a) y + sq (d - c) e + sq f (g - b)) :
    x = 0 ∧ a * (1 - u) / (b * u) = c * (1 - v) / (b * v) := by
  constructor
  · apply mul_left_cancel₀ (show 2 * (a + c) ≠ 0 by positivity)
    unfold sq at given
    linear_combination 2 * cf + 2 * ad - given
  · apply (div_eq_div_iff (by positivity) (by positivity)).mpr
    apply mul_left_cancel₀ (show a + c ≠ 0 by positivity)
    linear_combination -b * v * ck - b * u * al

end Bariz.Turkey.MO2007.P1
