module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-!
# Akdeniz University Mathematical Olympiad 1996, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1191405p5812778)

## Restatement

Find all real triples $(x,y,z)$ such that
$$
(x-y+z)^2=x^2-y^2+z^2.
$$

## Solution

Moving all terms to the left gives $2(x-y)(z-y)=0$.
Hence the solutions are exactly the triples with $x=y$ or $z=y$. $\square$
-/

namespace Bariz.Turkey.Akdeniz1996.P1

public theorem solution (x y z : ℝ) :
    (x - y + z) ^ 2 = x ^ 2 - y ^ 2 + z ^ 2 ↔ x = y ∨ z = y := by
  rw [← sub_eq_zero,
    show (x - y + z) ^ 2 - (x ^ 2 - y ^ 2 + z ^ 2) = 2 * ((x - y) * (z - y)) by ring,
    mul_eq_zero_iff_left two_ne_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero]

end Bariz.Turkey.Akdeniz1996.P1
