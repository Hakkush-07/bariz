module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Turkey JBMO Team Selection Test 2026, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3822394p37946467)

## Restatement

For positive real numbers $x,y,z$ with $x^2+y^2+z^2=2$, prove that
$$
\frac{1+xy}{xz+yz}+\frac{1+xz}{xy+yz}+\frac{1+yz}{xy+xz}\ge\frac{15}{4}.
$$

## Solution

The first numerator is $((x+y)^2+z^2)/2$. Completing the square gives
$$
\frac{1+xy}{xz+yz}=
\frac12+\frac38\left(\frac{x}{z}+\frac{y}{z}\right)
+\frac{(x+y-2z)^2}{8z(x+y)}.
$$
Drop the final square and sum. Each pair of reciprocal ratios contributes
at least $2$, giving $3/2+3\cdot 6/8=15/4$. Equality holds when $x=y=z$. $\square$
-/

namespace Bariz.Turkey.JTST2026.P5

variable {x y z : ℝ}

lemma one_term (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (h : x ^ 2 + y ^ 2 + z ^ 2 = 2) :
    1 / 2 + 3 / 8 * (x / z + y / z) ≤ (1 + x * y) / (x * z + y * z) := by
  rw [← add_mul]
  field_simp
  nlinarith [sq_nonneg (x + y - 2 * z)]

lemma reciprocal_pair (hx : 0 < x) (hy : 0 < y) : 2 ≤ x / y + y / x := by
  field_simp
  nlinarith [sq_nonneg (x - y)]

public theorem solution (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : x ^ 2 + y ^ 2 + z ^ 2 = 2) :
    (1 + x * y) / (x * z + y * z) + (1 + x * z) / (x * y + y * z) +
      (1 + y * z) / (x * y + x * z) ≥ 15 / 4 := by
  have a := one_term hx hy hz h
  have b := one_term hx hz hy (by linarith)
  have c := one_term hy hz hx (by linarith)
  rw [mul_comm z y] at b
  rw [mul_comm y x, mul_comm z x] at c
  linarith [reciprocal_pair hx hy, reciprocal_pair hy hz, reciprocal_pair hz hx]

end Bariz.Turkey.JTST2026.P5
