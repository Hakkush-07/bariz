module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2011, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h419812p2370444)

## Restatement

Let $I$ be the incenter of triangle $ABC$ and let $AD$ be a diameter
of its circumcircle. Points $E,F$ on rays $BA,CA$, respectively, satisfy
$$
BE=CF=\frac{AB+BC+CA}{2}.
$$
Show that $EF\perp DI$.

## Solution

Write $a=BC$, $b=CA$, $c=AB$ and $s=(a+b+c)/2$. Let $u,v$ be the
unit vectors from $A$ to $B,C$, respectively. Take $A$ as origin.
By Thales' theorem the projections of $D$ onto $AB,AC$ are $B,C$,
while those of $I$ are the two points of tangency of the incircle.
Thus
$$
(D-I)\cdot u=c-(s-a)=s-b,\qquad (D-I)\cdot v=b-(s-a)=s-c.
$$
But $F-E=(s-c)u-(s-b)v$, so $(D-I)\cdot(F-E)=0$. $\square$
-/

namespace Bariz.Turkey.TST2011.P2

@[expose] public def dot (u v : ℝ × ℝ) := u.1 * v.1 + u.2 * v.2

@[expose] public def scale (t : ℝ) (u : ℝ × ℝ) := (t * u.1, t * u.2)

public theorem solution {a b c s : ℝ} {D I u v : ℝ × ℝ}
    (perimeter : 2 * s = a + b + c)
    (db : dot D u = c) (dc : dot D v = b)
    (ib : dot I u = s - a) (ic : dot I v = s - a) :
    dot (D - I) (scale (b - s) v - scale (c - s) u) = 0 := by
  simp only [dot, scale, Prod.fst_sub, Prod.snd_sub] at *
  linear_combination (s - c) * (db - ib) - (s - b) * (dc - ic) + (c - b) * perimeter

end Bariz.Turkey.TST2011.P2
