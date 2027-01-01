module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Mathematical Olympiad 2010, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h382470p2119601)

## Restatement

Let $A,B$ be points on a circle with diameter $CD$, on opposite sides
of the line $CD$.
Another circle $\Gamma$ through $C,D$ meets the interior of segment
$AC$ at $E$ and meets line $BC$ again at $F$. The tangent to $\Gamma$
at $E$ meets $BC$ at $P$. Let $Q\ne E$ lie on the circumcircle of
$CEP$ with $QP=EP$. Put $R=AB\cap EF$ and let $S$ be the midpoint
of $EQ$. Prove that $DR\parallel PS$.

## Solution

Take $C=(0,0)$, $E=(1,0)$, $F=(x,y)$ and $D=(a,b)$. Write
$h=x^2+y^2$. The equation of $\Gamma$ is $X^2+Y^2=X+kY$,
so $h=x+ky$. Let $P=tF$. The tangent at $E$ gives $t(x-ky)=1$.
Write the equation of $(CEP)$ as $X^2+Y^2=X+jY$, so $th=x+jy$.

The common chord $EQ$ of $(CEP)$ and the circle with center $P$ and
radius $PE$ has equation
$$
(1-2tx)(X-1)+(j-2ty)Y=0.
$$
Substituting $F$ gives $t(2x-h)-1=0$. Thus $E,Q,F$ are collinear
and $PS\perp EF$.

Finally $A,B$ are the feet of the perpendiculars from $D$ to $CE,CF$,
since $CD$ is a diameter. By the Simson line theorem for triangle
$CEF$ and point $D$ on its circumcircle, the foot on $EF$ also lies
on $AB$, so it is $R$. Hence $DR\perp EF$, as desired. $\square$

## Formalization

The Simson line step is proved directly using $A=(a,0)$, $B=sF$
and $R=E+r(F-E)$.
-/

namespace Bariz.Turkey.MO2010.P4

private lemma simson {a b x y k s r : ℝ} (ha : 1 < a) (hs : s ≠ 0) (hy : y ≠ 0)
    (d : a ^ 2 + b ^ 2 = a + k * b) (f : x ^ 2 + y ^ 2 = x + k * y)
    (foot : s * (x ^ 2 + y ^ 2) = a * x + b * y)
    (line : s * (a - 1) = r * (a - s)) :
    (a - 1 - r * (x - 1)) * (x - 1) + (b - r * y) * y = 0 := by
  have ne : a - s ≠ 0 := by
    intro eq
    rw [eq, mul_zero] at line
    exact mul_ne_zero hs (sub_ne_zero.mpr ha.ne') line
  have aux : a ^ 2 - a - b * y + s * (x * (1 - a) + b * y) = 0 := by
    apply mul_left_cancel₀ (show x ^ 2 + y ^ 2 ≠ 0 by positivity)
    linear_combination y ^ 2 * d - b * y * f + (x * (1 - a) + b * y) * foot
  apply mul_left_cancel₀ ne
  linear_combination -aux + (1 - a) * foot +
    ((x - 1) ^ 2 + y ^ 2) * line

public theorem solution {a b x y k s r t j p q : ℝ}
    (ha : 1 < a) (hs : s ≠ 0) (hy : y ≠ 0)
    (d : a ^ 2 + b ^ 2 = a + k * b) (f : x ^ 2 + y ^ 2 = x + k * y)
    (foot : s * (x ^ 2 + y ^ 2) = a * x + b * y)
    (line : s * (a - 1) = r * (a - s))
    (tangent : t * (x - k * y) = 1) (pOn : t * (x ^ 2 + y ^ 2) = x + j * y)
    (qOn : p ^ 2 + q ^ 2 = p + j * q) (ne : p ≠ 1 ∨ q ≠ 0)
    (equal : (p - t * x) ^ 2 + (q - t * y) ^ 2 = (1 - t * x) ^ 2 + (t * y) ^ 2) :
    (a - 1 - r * (x - 1)) * (q / 2 - t * y) =
      (b - r * y) * ((1 + p) / 2 - t * x) := by
  have h := simson ha hs hy d f foot line
  have chord : (1 - 2 * t * x) * (p - 1) + (j - 2 * t * y) * q = 0 := by
    linear_combination equal - qOn
  have hit : (1 - 2 * t * x) * (x - 1) + (j - 2 * t * y) * y = 0 := by
    linear_combination tangent - t * f - pOn
  have ht := left_ne_zero_of_mul (tangent.trans_ne one_ne_zero)
  have hn : 1 - 2 * t * x ≠ 0 := by
    intro eq
    apply mul_ne_zero ht (show x ^ 2 + y ^ 2 ≠ 0 by positivity)
    linear_combination t * f - tangent - eq
  have col : (p - 1) * y = (x - 1) * q := by
    apply mul_left_cancel₀ hn
    linear_combination y * chord - q * hit
  have nq : q ≠ 0 := by
    intro eq
    rw [eq, mul_zero] at col
    exact mul_ne_zero (sub_ne_zero.mpr (ne.resolve_right (not_not.mpr eq))) hy col
  have perp : ((1 + p) / 2 - t * x) * (x - 1) + (q / 2 - t * y) * y = 0 := by
    apply mul_left_cancel₀ nq
    linear_combination y * equal / 2 - ((1 + p) / 2 - t * x) * col
  apply mul_left_cancel₀ hy
  linear_combination (a - 1 - r * (x - 1)) * perp - ((1 + p) / 2 - t * x) * h

end Bariz.Turkey.MO2010.P4
