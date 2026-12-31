module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Akdeniz University Mathematical Olympiad 1998, High School 3, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1191711p5815459)

## Restatement

Given three odd integers, prove that one can find a fourth odd integer
such that the sum of the squares of the four integers is a perfect square.

## Solution

Let $S$ be the sum of the first three squares. Since $S\equiv3\pmod4$,
the number $d=(S-1)/2$ is odd. Now $S+d^2=(d+1)^2$, as desired. $\square$
-/

namespace Bariz.Turkey.Akdeniz1998.P3_1

public theorem solution (x y z : ℤ) (hx : Odd x) (hy : Odd y) (hz : Odd z) :
    ∃ d : ℤ, 0 < d ∧ Odd d ∧ ∃ m : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + d ^ 2 = m ^ 2 := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  obtain ⟨c, rfl⟩ := hz
  let r := a * (a + 1) + b * (b + 1) + c * (c + 1)
  have nonneg (k : ℤ) : 0 ≤ k * (k + 1) := by
    rcases le_or_gt 0 k with h | h
    · exact mul_nonneg h (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos h.le (by omega)
  have hr : 0 ≤ r :=
    add_nonneg (add_nonneg (nonneg a) (nonneg b)) (nonneg c)
  refine ⟨2 * r + 1, by omega, ⟨r, rfl⟩, 2 * r + 2, ?_⟩
  unfold r
  ring

end Bariz.Turkey.Akdeniz1998.P3_1
