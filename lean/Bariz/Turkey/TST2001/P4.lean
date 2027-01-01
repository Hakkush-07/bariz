module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Turkey Team Selection Test 2001, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h528185p3003610)

## Restatement

Find all integer pairs $(x,y)$ satisfying
$$
5^x=1+4y+y^4.
$$

## Solution

Since the right side is an integer, $x\ge0$. Modulo $3$ the right side
is always $0$ or $1$, so $x$ is even. Write $5^x=t^2$.

For $y\ge3$ we have
$$
(y^2)^2<1+4y+y^4<(y^2+1)^2.
$$
For $y\le-3$ we instead get
$$
(y^2-1)^2<1+4y+y^4<(y^2)^2.
$$
Both are impossible since the bounds are consecutive squares.
For $y=-2,-1,0,1,2$ the right side is respectively $9,-2,1,6,25$.
The only solutions are $(x,y)=(0,0),(2,2)$. $\square$
-/

namespace Bariz.Turkey.TST2001.P4

private lemma small {y t : ℤ} (ht : 0 < t) (h : t ^ 2 = 1 + 4 * y + y ^ 4) :
    -2 ≤ y ∧ y ≤ 2 := by
  constructor
  · by_contra! bad
    have lt : t < y ^ 2 := by
      by_contra! ge
      nlinarith [mul_nonneg (sub_nonneg.mpr ge) (sq_nonneg y)]
    have le : t ≤ y ^ 2 - 1 := by omega
    nlinarith [mul_nonneg (sub_nonneg.mpr le) (show 0 ≤ t by omega)]
  · by_contra! bad
    have gt : y ^ 2 < t := by
      by_contra! le
      nlinarith [mul_nonneg (sub_nonneg.mpr le) (show 0 ≤ t by omega)]
    have le : y ^ 2 + 1 ≤ t := by omega
    nlinarith [mul_nonneg (sub_nonneg.mpr le) (sq_nonneg y)]

public theorem solution (x y : ℤ) :
    (5 : ℚ) ^ x = ((1 + 4 * y + y ^ 4 : ℤ) : ℚ) ↔
      (x = 0 ∧ y = 0) ∨ (x = 2 ∧ y = 2) := by
  constructor
  · intro h
    have hx : 0 ≤ x := by
      by_contra! neg
      have hi := zpow_lt_one_of_neg₀ (by norm_num : (1 : ℚ) < 5) neg
      have lo := zpow_pos (by norm_num : (0 : ℚ) < 5) x
      rw [h] at hi lo
      norm_cast at hi lo
      omega
    lift x to ℕ using hx
    rw [zpow_natCast] at h
    have h : (5 : ℤ) ^ x = 1 + 4 * y + y ^ 4 := by exact_mod_cast h
    have d : 2 ∣ x := by
      have e : (5 : ZMod 3) ^ x = 1 + 4 * y + y ^ 4 := by
        simpa using congrArg (Int.cast : ℤ → ZMod 3) h
      by_contra ne
      rw [show x = 2 * (x / 2) + 1 by omega, pow_succ, pow_mul,
        show (5 : ZMod 3) ^ 2 = 1 by decide, one_pow, one_mul] at e
      exact (by decide : ∀ a : ZMod 3, 5 ≠ 1 + 4 * a + a ^ 4) y e
    obtain ⟨k, rfl⟩ := d
    rw [mul_comm 2, pow_mul] at h
    obtain ⟨lo, hi⟩ := small (pow_pos (by decide : (0 : ℤ) < 5) k) h
    have b : k ≤ 1 := by
      by_contra! gt
      have le : (5 : ℤ) ^ 2 ≤ 5 ^ k := pow_le_pow_right₀ (by decide) gt
      interval_cases y <;> nlinarith
    interval_cases k <;> interval_cases y <;> norm_num at *
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

end Bariz.Turkey.TST2001.P4
