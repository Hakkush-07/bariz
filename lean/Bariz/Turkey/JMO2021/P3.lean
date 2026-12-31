module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Turkey Junior Mathematical Olympiad 2021, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2752328p24036811)

## Restatement

Let $x,y,z$ be real numbers satisfying $x+y+z=2$ and $xy+yz+zx=1$.
Find the maximum possible value of $x-y$.

## Solution

Using $x+y=2-z$ and $xy=1-z(2-z)$ we have
$$
(x-y)^2=(2-z)^2-4(1-z)^2
=\frac43-3\left(z-\frac23\right)^2\le\frac43.
$$
Hence $x-y\le 2\sqrt3/3$. Equality is attained at
$$
(x,y,z)=\left(\frac{2+\sqrt3}3,\frac{2-\sqrt3}3,\frac23\right).\quad\square
$$
-/

namespace Bariz.Turkey.JMO2021.P3

public theorem solution :
    IsGreatest {t : ℝ | ∃ x y z : ℝ, x + y + z = 2 ∧
      x * y + y * z + z * x = 1 ∧ x - y = t} (2 * Real.sqrt 3 / 3) := by
  have sq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  constructor
  · refine ⟨(2 + Real.sqrt 3) / 3, (2 - Real.sqrt 3) / 3, 2 / 3, by ring, ?_, by ring⟩
    linarith
  · rintro _ ⟨x, y, z, sum, pair, rfl⟩
    have eq : (x - y) ^ 2 = 4 / 3 - 3 * (z - 2 / 3) ^ 2 := by
      linear_combination (x + y + 3 * z + 2) * sum - 4 * pair
    nlinarith [sq_nonneg (z - 2 / 3), Real.sqrt_nonneg 3]

end Bariz.Turkey.JMO2021.P3
