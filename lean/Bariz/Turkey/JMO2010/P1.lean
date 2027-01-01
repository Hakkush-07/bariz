module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Junior Mathematical Olympiad 2010, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h419969p2371571)

## Restatement

A circle through vertex $A$ of a rectangle $ABCD$ meets the interior of
side $AB$ at $E$. A tangent from $B$ touches the circle at $T$, and
$F$ is the point on $BC$ with $BF=BT$. If $\angle CDF=\angle BFE$,
prove that $\angle EDF=\angle CDF$.

## Solution

By the power of $B$, we have $BF^2=BT^2=BA\cdot BE$. Hence
$$
\tan\angle EAF=\frac{BF}{BA}=\frac{BE}{BF}=\tan\angle BFE.
$$
Thus $\angle EAF=\angle CDF$, since both are acute.

Also $DF\perp EF$ since $\angle CDF=\angle BFE$ and $CD\perp BF$.
Consequently $A,E,F,D$ are concyclic, and
$\angle EDF=\angle EAF=\angle CDF$. $\square$

## Formalization

With $B=(0,0)$, write $A=(a,0)$, $E=(e,0)$, $F=(0,f)$ and
$D=(a,f+g)$. Angles are compared by the quotient of the determinant
and scalar product of their vectors.
-/

namespace Bariz.Turkey.JMO2010.P1

public theorem solution {a e f g : ℝ} (ha : 0 < a) (ea : e < a)
    (hf : 0 < f) (hg : 0 ≤ g) (tangent : f ^ 2 = a * e)
    (angle : g / a = e / f) :
    (a * (f + g) - (a - e) * g) / ((a - e) * a + (f + g) * g) = g / a := by
  have ge := (div_eq_div_iff ha.ne' hf.ne').mp angle
  have fg : f = g := by
    apply mul_right_cancel₀ hf.ne'
    linear_combination tangent - ge
  subst g
  have h := sub_pos.mpr ea
  apply (div_eq_div_iff (by positivity) ha.ne').mpr
  linear_combination -2 * f * tangent

end Bariz.Turkey.JMO2010.P1
