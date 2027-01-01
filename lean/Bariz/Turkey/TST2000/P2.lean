module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2000, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h396240p2203314)

## Restatement

In triangle $ABC$ the internal and external bisectors at $A$
meet $BC$ at $D,E$, respectively. The line $AC$ meets the circle
with diameter $DE$ again at $F$. The tangent to the circle $ABF$
at $A$ meets the circle with diameter $DE$ again at $G$. Prove
that $AF=AG$.

## Solution

Use unit vectors along $AB,AC$ as axes, with $A$ the origin.
Put $B=(b,0)$, $C=(0,c)$, $u=\cos A$ and $Q(x,y)=x^2+2uxy+y^2$.
The bisectors give $D=(d,d)$ and $E=(e,-e)$, where
$(b+c)d=bc$ and $(c-b)e=bc$. Hence $2de=b(d+e)$.

The circle with diameter $DE$ has equation $Q=px+fy$ where
$$
p=(1+u)d+(1-u)e,\qquad f=(1+u)d-(1-u)e.
$$
Thus $F=(0,f)$. Using $2de=b(d+e)$ gives
$(p-b)^2=b^2+f^2-2ubf$.
The circle $ABF$ has equation $Q=bx+fy$, so its tangent at $A$
is $bx+fy=0$. At $G=(x,y)$ we therefore have $Q=(p-b)x$ and
$$
f^2 Q=(f^2+b^2-2ubf)x^2=(p-b)^2 x^2=Q^2.
$$
Since $Q=AG^2>0$, this proves $AF^2=f^2=AG^2$. $\square$
-/

namespace Bariz.Turkey.TST2000.P2

public theorem solution {b c d e u p f x y : ℝ} (hc : 0 < c)
    (bis : (b + c) * d = b * c) (ext : (c - b) * e = b * c)
    (hp : p = (1 + u) * d + (1 - u) * e) (hf : f = (1 + u) * d - (1 - u) * e)
    (onG : x ^ 2 + 2 * u * x * y + y ^ 2 = p * x + f * y)
    (tangent : b * x + f * y = 0) (ne : 0 < x ^ 2 + 2 * u * x * y + y ^ 2) :
    f ^ 2 = x ^ 2 + 2 * u * x * y + y ^ 2 := by
  have harm : 2 * d * e = b * (d + e) := by
    apply mul_left_cancel₀ hc.ne'
    linear_combination e * bis + d * ext
  have factor : (p - b) ^ 2 = b ^ 2 + f ^ 2 - 2 * u * b * f := by
    rw [hp, hf]
    linear_combination 2 * (1 - u ^ 2) * harm
  let q := x ^ 2 + 2 * u * x * y + y ^ 2
  have g : q = (p - b) * x := by unfold q; linarith
  apply mul_right_cancel₀ (show q ≠ 0 from ne.ne')
  change f ^ 2 * q = q * q
  calc
    _ = (b ^ 2 + f ^ 2 - 2 * u * b * f) * x ^ 2 := by
      unfold q
      linear_combination (f * y - b * x + 2 * u * x * f) * tangent
    _ = _ := by rw [← factor, g]; ring

end Bariz.Turkey.TST2000.P2
