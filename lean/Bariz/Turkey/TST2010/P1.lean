module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2010, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h364699p2004361)

## Restatement

Points $D,E,F$ lie in the interiors of $AB,BC,CA$, respectively, in
triangle $ABC$. Suppose that $AD=AF$, $BD=BE$ and $DE=DF$. Let $I$
be the incenter, and let the tangent at $A$ to the circumcircle of
$ABI$ meet line $BI$ at $K$. If $AK=AD$, prove that $AK=EK$.

## Solution

Put $AB=a$, $BD=d$, $AD=x$. From the two isosceles triangles we get
$x\sin(A/2)=d\sin(B/2)$. Thus by the sine rule in $ABI$,
$$
\frac{AI}{BI}=\frac{x}{d}.
$$
Write $K=B+t(I-B)$. By the power of $K$,
$t(t-1)BI^2=x^2$. Expanding $AK^2=x^2$ and subtracting gives
$t(a^2-AI^2)=a^2$. Since $\angle AIB$ is obtuse, $AI<a$ and $t>0$.
Thus
$$
x^2=t(t-1)BI^2=\frac{t^2AI^2BI^2}{a^2},
\qquad tBI^2=ad.
$$
If $u$ is the projection of $BI$ on $BA$, then
$2atu=a^2+tBI^2=a(a+d)$. Thus $K$ lies on the perpendicular bisector
of $AD$. Finally $D,E$ are reflections in $BI$, so $AK=DK=EK$.
$\square$
-/

namespace Bariz.Turkey.TST2010.P1

/-- The half-angle sines are s and w. R and L are BI² and AI².
Both BI and BK are measured from B, with BK=t BI signed.
D and E have equal projection onto the angle bisector. -/
public theorem solution {a d x s w R L t u : ℝ}
    (ha : 0 < a) (hd : 0 < d) (hx : 0 < x) (hs : 0 < s)
    (hr : 0 < R) (lt : L < a ^ 2)
    (eq : x * s = d * w) (sines : L * s ^ 2 = R * w ^ 2)
    (ai : L = a ^ 2 + R - 2 * a * u)
    (power : t * (t - 1) * R = x ^ 2) (ak : a ^ 2 + t ^ 2 * R - 2 * a * t * u = x ^ 2) :
    d ^ 2 + t ^ 2 * R - 2 * d * t * u = x ^ 2 := by
  have ratio : L * d ^ 2 = R * x ^ 2 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hs.ne')
    linear_combination d ^ 2 * sines - R * (x * s + d * w) * eq
  have rel : t * (a ^ 2 - L) = a ^ 2 := by
    linear_combination power - ak - t * ai
  have ht := pos_of_mul_pos_left (by rw [rel]; positivity : 0 < t * (a ^ 2 - L))
    (sub_pos.mpr lt).le
  have sq : (t * R) ^ 2 = (a * d) ^ 2 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hx.ne')
    linear_combination -t * R * d ^ 2 * rel - t ^ 2 * R * ratio + a ^ 2 * d ^ 2 * power
  have prod := (sq_eq_sq₀ (by positivity) (by positivity)).mp sq
  have proj : 2 * t * u = a + d := by
    apply mul_left_cancel₀ ha.ne'
    linear_combination power - ak + prod
  linear_combination ak + (a - d) * proj

end Bariz.Turkey.TST2010.P1
