module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Mathematical Olympiad 1999, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h383460p2126804)

## Restatement

An acute triangle $ABC$ has circumradius $R$ and altitudes
$AD,BE,CF$ of lengths $h_1,h_2,h_3$. Let $t_1,t_2,t_3$ be the
tangent lengths from $A,B,C$, respectively, to the circumcircle
of $DEF$. Prove that
$$
\sum_{i=1}^3\left(\frac{t_i}{\sqrt{h_i}}\right)^2\le\frac32R.
$$

## Solution

Write $a=BC$, $b=CA$, $c=AB$ and $x=\cos A$, $y=\cos B$, $z=\cos C$.
On $AB$ the power of a point at distance $s$ from $A$ is a monic
quadratic in $s$ vanishing at $AF=bx$. Its values at the ends
are $t_1^2,t_2^2$, and $BF=ay$. Thus
$$
\frac{t_1^2}{bx}+\frac{t_2^2}{ay}=c.
$$
Indeed, if the other root is $s_0$, the two terms are $s_0$ and
$c-s_0$. Divide by $c$ and repeat on the other two sides.
The three quantities $t_1^2/(bcx)$, $t_2^2/(cay)$ and $t_3^2/(abz)$
add to $1$ in pairs, so all equal $1/2$. Since $h_1=bc/(2R)$
by the sine rule, the required sum equals $R(x+y+z)$.

Finally, the unit vectors along $AB,BC,CA$ have pairwise dot
products $-y,-z,-x$. Their sum has squared length $3-2(x+y+z)\ge0$,
proving the bound. $\square$

## Formalization

The three equations for the power along the sides are given using
the projected lengths $bx,ay$ and their cyclic counterparts.
We write the three unit vectors in rectangular coordinates.
-/

namespace Bariz.Turkey.MO1999.P5

open Real

private lemma side {a b c x y t u : ℝ} (hc : 0 < c)
    (chord : t ^ 2 / (b * x) + u ^ 2 / (a * y) = c) :
    t ^ 2 / (b * c * x) + u ^ 2 / (c * a * y) = 1 := by
  calc
    _ = (t ^ 2 / (b * x) + u ^ 2 / (a * y)) / c := by
      rw [add_div, div_div, div_div, mul_right_comm b c x, mul_assoc c a y,
        mul_comm c (a * y)]
    _ = 1 := by rw [chord, div_self hc.ne']

private lemma term {t h x r k : ℝ} (hh : 0 < h) (hx : 0 < x) (hk : 0 < k)
    (alt : 2 * r * h = k) (half : t ^ 2 / (k * x) = 1 / 2) :
    (t / √h) ^ 2 = r * x := by
  rw [div_pow, sq_sqrt hh.le]
  apply (div_eq_iff hh.ne').mpr
  have e := (div_eq_iff (by positivity)).mp half
  linear_combination e - x * alt / 2

public theorem solution {a b c x y z R h i j t u v p q m n l w : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hr : 0 < R)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hh : 0 < h) (hi : 0 < i) (hj : 0 < j)
    (ab : p ^ 2 + q ^ 2 = 1) (bc : m ^ 2 + n ^ 2 = 1) (ca : l ^ 2 + w ^ 2 = 1)
    (ax : p * l + q * w = -x) (by' : p * m + q * n = -y) (cz : m * l + n * w = -z)
    (ad : 2 * R * h = b * c) (be : 2 * R * i = c * a) (cf : 2 * R * j = a * b)
    (f : t ^ 2 / (b * x) + u ^ 2 / (a * y) = c)
    (d : u ^ 2 / (c * y) + v ^ 2 / (b * z) = a)
    (e : v ^ 2 / (a * z) + t ^ 2 / (c * x) = b) :
    (t / √h) ^ 2 + (u / √i) ^ 2 + (v / √j) ^ 2 ≤ 3 / 2 * R := by
  have sf := side hc f
  have sd := side ha d
  have se := side hb e
  have bound : x + y + z ≤ 3 / 2 := by
    linarith [sq_nonneg (p + m + l), sq_nonneg (q + n + w)]
  rw [term (t := t) hh hx (mul_pos hb hc) ad (by linarith only [sf, sd, se]),
    term (t := u) hi hy (mul_pos hc ha) be (by linarith only [sf, sd, se]),
    term (t := v) hj hz (mul_pos ha hb) cf (by linarith only [sf, sd, se])]
  linarith only [mul_le_mul_of_nonneg_right bound hr.le]

end Bariz.Turkey.MO1999.P5
