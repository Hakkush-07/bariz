module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Akdeniz University Mathematical Olympiad 1997, High School 2, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1191668p5815263)

## Restatement

For real numbers $1\le x\le y\le z\le t\le100$, find the minimum of
$$
\frac{x}{y}+\frac{z}{t}.
$$

## Solution

Since $x\ge1$, $z\ge y$ and $t\le100$, we have
$$
\frac{x}{y}+\frac{z}{t}\ge\frac1y+\frac{y}{100}
=\frac15+\frac{(y-10)^2}{100y}\ge\frac15.
$$
Taking $(x,y,z,t)=(1,10,10,100)$ gives the minimum $\frac15$. $\square$
-/

namespace Bariz.Turkey.Akdeniz1997.P2_2

public theorem solution :
    IsLeast {s : ℝ | ∃ x y z t : ℝ, 1 ≤ x ∧ x ≤ y ∧ y ≤ z ∧ z ≤ t ∧ t ≤ 100 ∧
      x / y + z / t = s} (1 / 5) := by
  constructor
  · exact ⟨1, 10, 10, 100, by norm_num⟩
  · rintro s ⟨x, y, z, t, hx, hxy, hyz, hzt, ht, rfl⟩
    have hy : 0 < y := by linarith
    calc
      (1 : ℝ) / 5 ≤ 1 / y + y / 100 := by
        field_simp
        linarith [sq_nonneg (y - 10)]
      _ ≤ x / y + z / t := add_le_add (div_le_div_of_nonneg_right hx hy.le)
        (div_le_div₀ (hy.le.trans hyz) hyz (by linarith) ht)

end Bariz.Turkey.Akdeniz1997.P2_2
