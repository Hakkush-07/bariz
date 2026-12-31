module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey Mathematical Olympiad 2011, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h451276p2537737)

## Restatement

Let $D$ be an interior point of side $BC$ of triangle $ABC$ and let $E$
be the midpoint of $CD$. A point $F$ on $AC$ satisfies $FE\perp BC$
and $AF\cdot BC=AC\cdot EC$. The circumcircle of $ADC$ meets segment $AB$
again at $G$. Prove that the tangent at $F$ to the circumcircle of $AGF$
is also tangent to the circumcircle of $BGE$.

## Solution

We show that the common tangent is $FE$. Take $B=(0,0)$, $C=(1,0)$,
$E=(e,0)$, $D=(d,0)$, $F=(e,h)$ and $A=(x,y)$. Then $d=2e-1$.
Since $CF/CA=1-EC=e$, we have
$$
ex=d,\qquad ey=h.
$$
Let $G=(tx,ty)$. By the power of $B$ with respect to $(ADC)$,
$$
t(x^2+y^2)=BA\cdot BG=BD\cdot BC=d.
$$
Thus $BG^2=td=etx$, so $G$ lies on the circle with diameter $BE$.
This circle is tangent to $FE$ at $E$.

The power of $B$ with respect to $(AGF)$ is also $d$. Write its
equation as $X^2+Y^2-uX-vY+d=0$. Substituting $A$ and multiplying
by $e^2$ gives
$$
d^2+h^2-ued-veh+de^2=0.
$$
Subtract $d$ times the equation at $F$. The result is
$(1-e)h(2h-v)=0$. Hence the center has height $v/2=h$, so $FE$
is indeed the tangent at $F$. $\square$
-/

namespace Bariz.Turkey.MO2011.P2

/-- The constant term is the power of B. Recover it from the two intersections
of a circle with the line through B in direction (x,y). -/
private lemma secant {x y t u v c : ℝ} (ht : t ≠ 1)
    (a : x ^ 2 + y ^ 2 - u * x - v * y + c = 0)
    (g : (t * x) ^ 2 + (t * y) ^ 2 - u * (t * x) - v * (t * y) + c = 0) :
    t * (x ^ 2 + y ^ 2) = c := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr ht)
  linear_combination g - t * a

/-- The centers of (AGF) and (BGE) have heights v/2 and w/2. -/
public theorem solution {d e h x y t q u v c w : ℝ} (hd : 0 < d) (he : e < 1)
    (hh : 0 < h) (ht : t ≠ 1) (mid : d = 2 * e - 1)
    (fx : e * x = d) (fy : e * y = h)
    (a : x ^ 2 + y ^ 2 - (1 + d) * x - q * y + d = 0)
    (g : (t * x) ^ 2 + (t * y) ^ 2 - (1 + d) * (t * x) - q * (t * y) + d = 0)
    (a' : x ^ 2 + y ^ 2 - u * x - v * y + c = 0)
    (g' : (t * x) ^ 2 + (t * y) ^ 2 - u * (t * x) - v * (t * y) + c = 0)
    (f : e ^ 2 + h ^ 2 - u * e - v * h + c = 0)
    (b : (t * x) ^ 2 + (t * y) ^ 2 - e * (t * x) - w * (t * y) = 0) :
    v = 2 * h ∧ w = 0 := by
  have power := secant ht a g
  have constant := (secant ht a' g').symm.trans power
  subst c
  constructor
  · have scaled : d ^ 2 + h ^ 2 - u * e * d - v * e * h + d * e ^ 2 = 0 := by
      linear_combination e ^ 2 * a' - (e * x + d - u * e) * fx - (e * y + h - v * e) * fy
    apply mul_left_cancel₀ (mul_pos (sub_pos.mpr he) hh).ne'
    linear_combination -scaled + d * f + (v * h - h ^ 2) * mid
  · have tn : t ≠ 0 := by
      intro eq
      rw [eq, zero_mul] at power
      exact hd.ne power
    have yn := right_ne_zero_of_mul (fy.trans_ne hh.ne')
    apply mul_left_cancel₀ (mul_ne_zero tn yn)
    linear_combination t * power - t * fx - b

end Bariz.Turkey.MO2011.P2
