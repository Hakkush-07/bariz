module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey JBMO Team Selection Test 2018, Problem 8

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2043847p14473658)

## Restatement

Let $x,y,z$ be positive real numbers such that $\sqrt x,\sqrt y,\sqrt z$
are the side lengths of a triangle and
$$
\frac xy+\frac yz+\frac zx=5.
$$
Prove that
$$
\frac{x(y^2-2z^2)}z+\frac{y(z^2-2x^2)}x+\frac{z(x^2-2y^2)}y\ge0.
$$

## Solution

Put $q=xy+yz+zx$. Multiplying the given equality by $q$ gives
$$
5q=x^2+y^2+z^2+q+\frac{xy^2}{z}+\frac{yz^2}{x}+\frac{zx^2}{y}.
$$
Thus the left side of the required inequality is $2q-x^2-y^2-z^2$.
Writing $a=\sqrt x$, $b=\sqrt y$, $c=\sqrt z$, this factors as
$$
(a+b+c)(a+b-c)(b+c-a)(c+a-b),
$$
which is positive by the triangle inequalities.
$\square$
-/

namespace Bariz.Turkey.JTST2018.P8

open Real

private lemma triangle {a b c : ℝ} (ha : a < b + c) (hb : b < c + a) (hc : c < a + b) :
    0 < 2 * (a ^ 2 * b ^ 2 + b ^ 2 * c ^ 2 + c ^ 2 * a ^ 2) -
      (a ^ 2) ^ 2 - (b ^ 2) ^ 2 - (c ^ 2) ^ 2 := by
  have hp : 0 < (a + b + c) * (a + b - c) * (b + c - a) * (c + a - b) :=
    mul_pos (mul_pos (mul_pos (by linarith) (sub_pos.mpr hc)) (sub_pos.mpr ha)) (sub_pos.mpr hb)
  linarith

public theorem solution {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (ha : √x < √y + √z) (hb : √y < √z + √x) (hc : √z < √x + √y)
    (h : x / y + y / z + z / x = 5) :
    0 ≤ x * (y ^ 2 - 2 * z ^ 2) / z + y * (z ^ 2 - 2 * x ^ 2) / x +
      z * (x ^ 2 - 2 * y ^ 2) / y := by
  have hp := triangle ha hb hc
  rw [sq_sqrt hx.le, sq_sqrt hy.le, sq_sqrt hz.le] at hp
  apply le_of_lt
  refine hp.trans_eq ?_
  calc
    _ = (x * y + y * z + z * x) * ((x / y + y / z + z / x) - 3) -
        x ^ 2 - y ^ 2 - z ^ 2 := by rw [h]; ring
    _ = _ := by field_simp; ring

end Bariz.Turkey.JTST2018.P8
