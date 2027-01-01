module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Mathematical Olympiad 1996, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h421471p2381062)

## Restatement

A circle touches the sides $AD,DC,CB$ of a convex quadrilateral
$ABCD$ at $K,L,M$, respectively. The line through $L$ parallel to
$AD$ meets $KM$ at $N$ and $KC$ at $P$. Prove that $PL=PN$.

## Solution

Choose $K=(0,0)$, the vertical line $AD$ and the circle with center
$(1,0)$ and radius $1$. A line of slope $t$ through $K$ meets the
circle again at
$$
\left(\frac2{1+t^2},\frac{2t}{1+t^2}\right).
$$
The tangent there is $(1-t^2)x+2ty=2$. Let $u,v$ be the slopes
of $KL,KM$ and write $C=(c,d)$. Subtracting the two tangent
equations at $C$ gives $(u-v)(2d-(u+v)c)=0$. As $u\ne v$ and
$c>0$, the slope of $KC$ is $(u+v)/2$. On the vertical line
through $L$, this says exactly that $P$ is the midpoint of $LN$.
$\square$
-/

namespace Bariz.Turkey.MO1996.P4

/-- A point (c,d) lies on the tangent at (x,t x) of the normalized circle. -/
@[expose] public def tangent (c d x t : ℝ) :=
  x ≠ 0 ∧ x ^ 2 + (t * x) ^ 2 = 2 * x ∧ (x - 1) * c + t * x * d = x

private lemma slope {c d x t : ℝ} (h : tangent c d x t) :
    (1 - t ^ 2) * c + 2 * t * d = 2 := by
  have e : (1 + t ^ 2) * x = 2 := by
    apply mul_left_cancel₀ h.1
    linear_combination h.2.1
  linear_combination (1 + t ^ 2) * h.2.2 - (c + t * d - 1) * e

public theorem solution {c d l m u v p : ℝ} (hc : 0 < c)
    (dc : tangent c d l u) (bc : tangent c d m v) (distinct : u ≠ v)
    (kc : c * p = d * l) : |p - u * l| = |v * l - p| := by
  have avg : 2 * d = (u + v) * c := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr distinct)
    linear_combination slope dc - slope bc
  apply congrArg abs
  apply mul_left_cancel₀ hc.ne'
  linear_combination 2 * kc + l * avg

end Bariz.Turkey.MO1996.P4
