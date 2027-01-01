module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Mathematical Olympiad 1995, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h112709p640340)

## Restatement

In an acute triangle $ABC$, let $K$ be the radical center of the
circles with diameters $BC,CA,AB$. The segments $AK,BK,CK$ meet
these circles at $D,E,F$, respectively. If $u,x,y,z$ are the
areas of $ABC,DBC,ECA,FAB$, respectively, prove that
$$
u^2=x^2+y^2+z^2.
$$

## Solution

Use $K$ as origin. Its powers with respect to the three circles
are $B\cdot C,C\cdot A,A\cdot B$. Their equality shows that
$A\cdot(B-C)=0$, and similarly for $B,C$. Thus $K$ is the
orthocenter and lies inside $ABC$.

Write the common power as $h$, and let $p,q,r$ be the fractions
of $u$ occupied by $KBC,KCA,KAB$. Then $p+q+r=1$ and
$pA+qB+rC=0$. Taking the dot product with $A$ gives
$p|A|^2+(1-p)h=0$, so $h\ne0$.
Write $D=tA$. The diameter condition is
$$
0=(D-B)\cdot(D-C)=t^2|A|^2-2th+h.
$$
Eliminating $|A|^2$ gives $(1-p)t^2+2pt=p$. Hence
$$
(x/u)^2=(p+(1-p)t)^2=p.
$$
Cyclically, $(y/u)^2=q$ and $(z/u)^2=r$. Adding proves the
identity. $\square$

## Formalization

Use $a,b,c$ for the squared lengths of the three position vectors.
Use $i,j,k$ for the respective powers and $d,e,f$ for the
parameters of $D,E,F$ along $KA,KB,KC$. The equations for the area
fractions are the three scalar products of the barycentric identity
with those vectors. The proof also works with signed areas.
-/

namespace Bariz.Turkey.MO1995.P2

private lemma piece {a h p t u x : ℝ} (hn : h ≠ 0)
    (bar : p * a + (1 - p) * h = 0) (diam : t ^ 2 * a - 2 * t * h + h = 0)
    (area : x = u * (p + (1 - p) * t)) : x ^ 2 = p * u ^ 2 := by
  have key : (1 - p) * t ^ 2 + 2 * p * t = p := by
    apply mul_left_cancel₀ hn
    linear_combination t ^ 2 * bar - p * diam
  rw [area]
  linear_combination u ^ 2 * (1 - p) * key

public theorem solution {a b c i j k p q r d e f u x y z : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (sum : p + q + r = 1)
    (pow₁ : i = j) (pow₂ : j = k)
    (barA : p * a + q * k + r * j = 0) (barB : p * k + q * b + r * i = 0)
    (barC : p * j + q * i + r * c = 0)
    (onD : d ^ 2 * a - d * (j + k) + i = 0) (onE : e ^ 2 * b - e * (k + i) + j = 0)
    (onF : f ^ 2 * c - f * (i + j) + k = 0)
    (dbc : x = u * (p + (1 - p) * d)) (eca : y = u * (q + (1 - q) * e))
    (fab : z = u * (r + (1 - r) * f)) :
    u ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  subst i k
  have hn : j ≠ 0 := by
    intro h
    simp only [h, mul_zero, zero_add, add_zero] at barA barB barC
    rw [(mul_eq_zero.mp barA).resolve_right ha.ne', (mul_eq_zero.mp barB).resolve_right hb.ne',
      (mul_eq_zero.mp barC).resolve_right hc.ne'] at sum
    norm_num at sum
  have hx := piece (a := a) hn (by linear_combination barA - j * sum)
    (by linear_combination onD) dbc
  have hy := piece (a := b) hn (by linear_combination barB - j * sum)
    (by linear_combination onE) eca
  have hz := piece (a := c) hn (by linear_combination barC - j * sum)
    (by linear_combination onF) fab
  rw [hx, hy, hz]
  linear_combination -(u ^ 2 * sum)

end Bariz.Turkey.MO1995.P2
