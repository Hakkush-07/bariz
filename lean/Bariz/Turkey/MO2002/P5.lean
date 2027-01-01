module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Mathematical Olympiad 2002, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h395162p2196458)

## Restatement

In triangle $ABC$, take $D$ on ray $BA$ and $E$ on ray $CA$ with
$BD=BC=CE$. Suppose $A,D,E$ form a triangle. Let $O,I$ be the
circumcenter and incenter of $ABC$. Prove that the circumradius
of $ADE$ equals $OI$.

## Solution

Put $a=BC$, $b=CA$, $c=AB$. Take $A$ as origin and let $u,v$ be
the unit vectors along $AB,AC$. Then $D=(c-a)u$ and $E=(b-a)v$.
The projections of $I$ on both rays are the points of contact of
the incircle, at distance $(b+c-a)/2$ from $A$. Those of $O$ are
the midpoints of $AB,AC$. Therefore
$$
(I-O)\cdot u=\frac{b-a}{2},\qquad (I-O)\cdot v=\frac{c-a}{2}.
$$
Reflect $I-O$ in the angle bisector at $A$ to get $X$. Reflection
interchanges the two projections, so $X$ lies on the perpendicular
bisectors of $AD$ and $AE$. Hence $X$ is the circumcenter of
$ADE$, and $AX=OI$. $\square$

## Formalization

Use $u=(1,0)$, $v=(h,k)$ and $I-O=(x,y)$. The reflected point
is $(hx+ky,kx-hy)$.
-/

namespace Bariz.Turkey.MO2002.P5

public theorem solution {a b c h k x y : ℝ} (unit : h ^ 2 + k ^ 2 = 1)
    (ab : 2 * x = b + c - a - c) (ac : 2 * (h * x + k * y) = b + c - a - b) :
    ∃ p q : ℝ, p ^ 2 + q ^ 2 = x ^ 2 + y ^ 2 ∧
      (p - (c - a)) ^ 2 + q ^ 2 = x ^ 2 + y ^ 2 ∧
      (p - (b - a) * h) ^ 2 + (q - (b - a) * k) ^ 2 = x ^ 2 + y ^ 2 := by
  refine ⟨h * x + k * y, k * x - h * y, ?_, ?_, ?_⟩
  · linear_combination (x ^ 2 + y ^ 2) * unit
  · linear_combination (x ^ 2 + y ^ 2) * unit - (c - a) * ac
  · linear_combination ((x - (b - a)) ^ 2 + y ^ 2) * unit - (b - a) * ab

end Bariz.Turkey.MO2002.P5
