module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Turkey JBMO Team Selection Test 2021, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2570838p22068117)

## Restatement

Let $x,y,z$ be real numbers with $z\ne0$ such that
$$
\left|\frac yz-xz\right|\le1,\qquad \left|yz+\frac xz\right|\le1.
$$
Find the maximum possible value of $x^3+2y$.

## Solution

Squaring and adding, we get
$$
2\ge (x^2+y^2)\left(z^2+\frac1{z^2}\right)\ge2(x^2+y^2).
$$
In particular, $x\le1$. Hence
$$
x^3+2y\le x^2+y^2+1\le2.
$$
Equality holds at $(x,y,z)=(0,1,1)$. $\square$
-/

namespace Bariz.Turkey.JTST2021.P4

private lemma square_le_one {a : ℝ} (h : |a| ≤ 1) : a ^ 2 ≤ 1 := by
  nlinarith [(abs_le.mp h).1, (abs_le.mp h).2]

public theorem solution :
    IsGreatest {s | ∃ x y z : ℝ, z ≠ 0 ∧ |y / z - x * z| ≤ 1 ∧
      |y * z + x / z| ≤ 1 ∧ x ^ 3 + 2 * y = s} 2 := by
  constructor
  · exact ⟨0, 1, 1, by norm_num⟩
  rintro _ ⟨x, y, z, hz, h₁, h₂, rfl⟩
  have eq : (y / z - x * z) ^ 2 + (y * z + x / z) ^ 2 =
      (x ^ 2 + y ^ 2) * (2 + (z - 1 / z) ^ 2) := by
    field_simp
    ring
  have disc : x ^ 2 + y ^ 2 ≤ 1 := by
    have nonneg := mul_nonneg (add_nonneg (sq_nonneg x) (sq_nonneg y)) (sq_nonneg (z - 1 / z))
    linarith [square_le_one h₁, square_le_one h₂]
  have le : x ≤ 1 := by nlinarith [sq_nonneg y]
  nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr le), sq_nonneg (y - 1)]

end Bariz.Turkey.JTST2021.P4
