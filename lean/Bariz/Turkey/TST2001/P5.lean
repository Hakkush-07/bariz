module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2001, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h528193p3003671)

## Restatement

In an acute triangle $ABC$, let $H$ be the orthocenter and $D$
the midpoint of $AC$. Prove that $DH$ passes through a common
point of the circumcircle of $ABC$ and the circle with diameter $BH$.

## Solution

Reflect $H$ across $D$ to $L$. Since $AHCL$ is a parallelogram,
$AL\parallel CH$ and $CL\parallel AH$. Hence $AL\perp AB$ and
$CL\perp CB$, so $BL$ is a diameter of the circumcircle.
Let $K$ be the projection of $B$ onto $HL$. If $K=B$ the claim
is immediate. Otherwise the perpendicularity $BK\perp HL$ puts
$K$ on both diameter circles, as required. $\square$

## Formalization

Use $A=(-a,0)$, $B=(0,b)$, $C=(c,0)$ and $H=(0,h)$.
The altitude from $A$ gives $bh=ac$. The circumcircle is
$x^2+y^2=(c-a)x+(b-h)y+ac$. We construct $K$ on the line
$H+t(2D-2H)$ by orthogonal projection.
-/

namespace Bariz.Turkey.TST2001.P5

public theorem solution {a b c h : ℝ} (hh : 0 < h) (alt : b * h = a * c) :
    ∃ t x y : ℝ, x = t * (c - a) ∧ y = h - 2 * h * t ∧
      x ^ 2 + y ^ 2 = (c - a) * x + (b - h) * y + a * c ∧
      x ^ 2 + (y - b) * (y - h) = 0 := by
  let t := 2 * h * (h - b) / ((c - a) ^ 2 + 4 * h ^ 2)
  have proj : t * ((c - a) ^ 2 + 4 * h ^ 2) = 2 * h * (h - b) :=
    div_mul_cancel₀ _ (by positivity)
  refine ⟨t, t * (c - a), h - 2 * h * t, rfl, rfl, ?_, ?_⟩
  · linear_combination (t - 1) * proj + alt
  · linear_combination t * proj

end Bariz.Turkey.TST2001.P5
