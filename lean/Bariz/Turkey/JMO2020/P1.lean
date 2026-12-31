module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Turkey Junior Mathematical Olympiad 2020, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2476049p20756123)

## Restatement

Determine all real pairs $(x,y)$ satisfying
$$
2x^2+y^2+7=2(x+1)(y+1).
$$

## Solution

Bringing all the terms to one side and completing the squares, we obtain
$$
(x-2)^2+(x-y+1)^2=0.
$$
Both squares must vanish. Thus the only solution is $(2,3)$. $\square$
-/

namespace Bariz.Turkey.JMO2020.P1

public theorem solution (x y : ℝ) :
    2 * x ^ 2 + y ^ 2 + 7 = 2 * (x + 1) * (y + 1) ↔ x = 2 ∧ y = 3 := by
  constructor
  · intro h
    have sum : (x - 2) ^ 2 + (x - y + 1) ^ 2 = 0 := by linarith
    rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _),
      sq_eq_zero_iff, sq_eq_zero_iff] at sum
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩
    norm_num

end Bariz.Turkey.JMO2020.P1
