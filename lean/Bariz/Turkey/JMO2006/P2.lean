module

public import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

/-!
# Turkey Junior Mathematical Olympiad 2006, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h517355p2910513)

## Restatement

Find all triples of integers $(x,y,z)$ such that
$$
x-yz=11,\qquad xz+y=13.
$$

## Solution

Squaring and adding gives $(x^2+y^2)(1+z^2)=290=2\cdot5\cdot29$.
Thus $1+z^2$ is one of $1,2,5,10,29,58,145,290$. The possible values
of $z$ are $0,\pm1,\pm2,\pm3,\pm12,\pm17$. Since
$$
x=\frac{11+13z}{1+z^2},\qquad y=\frac{13-11z}{1+z^2},
$$
substitution gives exactly
$$
(11,13,0),\ (12,1,1),\ (-1,12,-1),\ (-3,7,-2),\ (5,-2,3),\ (-1,1,-12).
$$
$\square$
-/

namespace Bariz.Turkey.JMO2006.P2

public theorem solution (x y z : ℤ) :
    (x - y * z = 11 ∧ x * z + y = 13) ↔
      (x = 11 ∧ y = 13 ∧ z = 0) ∨ (x = 12 ∧ y = 1 ∧ z = 1) ∨
      (x = -1 ∧ y = 12 ∧ z = -1) ∨ (x = -3 ∧ y = 7 ∧ z = -2) ∨
      (x = 5 ∧ y = -2 ∧ z = 3) ∨ (x = -1 ∧ y = 1 ∧ z = -12) := by
  constructor
  · rintro ⟨h, g⟩
    have e : (x ^ 2 + y ^ 2) * (1 + z ^ 2) = 290 := by
      nlinarith only [congrArg (· ^ 2) h, congrArg (· ^ 2) g]
    have a : 1 ≤ x ^ 2 + y ^ 2 := by
      by_contra! h₀
      have : x ^ 2 + y ^ 2 = 0 := by nlinarith
      rw [this, zero_mul] at e
      contradiction
    have b : z ^ 2 ≤ 289 := by
      nlinarith [mul_le_mul_of_nonneg_right a (show 0 ≤ 1 + z ^ 2 by nlinarith)]
    have lo : -17 ≤ z := by nlinarith
    have hi : z ≤ 17 := by nlinarith
    clear e a b
    interval_cases z <;> norm_num at * <;> omega
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> decide

end Bariz.Turkey.JMO2006.P2
