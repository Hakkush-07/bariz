module

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.LinearCombination

/-!
# Turkey Team Selection Test 2020, Problem 7

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2029931p14303739)

## Restatement

Let $A_1,A_2,B_1,B_2,C_1,C_2$ lie on a circle with
$A_1A_2\parallel B_1B_2\parallel C_1C_2$. For another point $M$
on this circle, put
$$
X=MA_1\cap B_2C_2,\qquad Y=MB_1\cap A_2C_2,\qquad
Z=MC_1\cap A_2B_2.
$$
Prove that $X,Y,Z$ are collinear.

## Solution

Apply Pascal's theorem to the hexagon $A_1MC_1C_2B_2A_2$.
The three intersections of opposite sides are $X,Z$ and the point
at infinity of $A_1A_2,C_1C_2$. Hence $X,Z$ lie on a line parallel
to $A_1A_2$. Interchanging $B$ and $C$ shows that $Y$ lies on this
line as well. $\square$

## Formalization

We prove this instance of Pascal directly. Rotate the unit circle so
that the parallel chords are vertical. With the parametrization
$$
T(a)=\left(\frac{1-a^2}{1+a^2},\frac{2a}{1+a^2}\right),
$$
we have $A_1=T(a)$ and $A_2=T(-a)$, and similarly for $b,c$.
Write $M=((r^2-s^2)/(r^2+s^2),2rs/(r^2+s^2))$ so that $r=0$
also allows the point omitted by $T$. The chord equations are linear.
Eliminating the ordinate gives a symmetric equation for the abscissa.
-/

namespace Bariz.Turkey.TST2020.P7

/-- Intersection of MA₁ and B₂C₂. The last condition says the
two chord equations have a unique solution. -/
public structure Crossing (r s a b c x y : ℝ) : Prop where
  onMA : (r - a * s) * x + (a * r + s) * y = r + a * s
  onBC : (1 - b * c) * x - (b + c) * y = 1 + b * c
  unique : (b + c) * (r - a * s) + (a * r + s) * (1 - b * c) ≠ 0

variable {r s a b c x y z u v w : ℝ}

private lemma same (X : Crossing r s a b c x u) (Y : Crossing r s b a c y v) :
    x = y := by
  apply mul_left_cancel₀ X.unique
  linear_combination (b + c) * X.onMA + (a * r + s) * X.onBC -
    (a + c) * Y.onMA - (b * r + s) * Y.onBC

/-- X, Y and Z all lie on the same vertical line. -/
public theorem solution (X : Crossing r s a b c x u)
    (Y : Crossing r s b a c y v) (Z : Crossing r s c a b z w) :
    x = y ∧ x = z := by
  have X' : Crossing r s a c b x u := by
    constructor
    · exact X.onMA
    · rw [mul_comm c b, add_comm c b]
      exact X.onBC
    · rw [mul_comm c b, add_comm c b]
      exact X.unique
  exact ⟨same X Y, same X' Z⟩

end Bariz.Turkey.TST2020.P7
