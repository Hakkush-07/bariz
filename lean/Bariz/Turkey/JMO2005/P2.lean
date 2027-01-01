module

public import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Turkey Junior Mathematical Olympiad 2005, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h517351p2910508)

## Restatement

Find all integer pairs $(x,y)$ such that
$$x^3+y^3=(x+y)^2.$$

## Solution

All pairs $(t,-t)$ work. Otherwise divide by $x+y$ and rearrange to get
$$
(x+y-2)^2+3(x-y)^2=4.
$$
If $x=y$ this gives $(2,2)$, since $x+y\ne0$. Otherwise $|x-y|=1$
and $x+y$ is either $1$ or $3$. Thus the remaining solutions are
$(0,1),(1,0),(1,2),(2,1)$. $\square$
-/

namespace Bariz.Turkey.JMO2005.P2

public theorem solution (x y : ℤ) :
    x ^ 3 + y ^ 3 = (x + y) ^ 2 ↔
      x + y = 0 ∨ (x = 2 ∧ y = 2) ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨
      (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) := by
  constructor
  · intro h
    have e : (x + y) * ((x + y - 2) ^ 2 + 3 * (x - y) ^ 2 - 4) = 0 := by
      linarith only [h]
    rcases mul_eq_zero.mp e with z | z
    · exact .inl z
    have d : -1 ≤ x - y ∧ x - y ≤ 1 := by
      constructor <;> by_contra! bad <;> nlinarith [sq_nonneg (x + y - 2)]
    have f : (x + y - 2) ^ 2 = 1 ∨ (x + y - 2) ^ 2 = 4 := by
      rcases (show x - y = -1 ∨ x - y = 0 ∨ x - y = 1 from by omega) with u | u | u
      all_goals rw [u] at z; omega
    have t : -2 ≤ x + y - 2 ∧ x + y - 2 ≤ 2 := by
      rcases f with f | f <;> constructor <;> by_contra! bad <;> nlinarith
    have ne : x + y ≠ 2 := by
      intro u
      rw [u] at f
      omega
    omega
  · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rw [show y = -x by omega]
      ring
    all_goals decide

end Bariz.Turkey.JMO2005.P2
