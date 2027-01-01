module

public import Mathlib.Data.Int.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith

/-!
# Turkey Mathematical Olympiad 1997, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h433822p2451052)

## Restatement

Find all integer pairs $(x,y)$ such that
$$
5x^2-6xy+7y^2=383.
$$

## Solution

Completing the square gives
$$
(5x-3y)^2+26y^2=1915,
$$
so $|y|\le8$. The original equation modulo $3$ gives $y^2-x^2\equiv2$,
hence $3\mid y$. Also $y$ is odd, since otherwise the equation modulo $4$
would give $x^2\equiv3$. Thus $y=\pm3$.

We now have $5x-3y=\pm41$. The integral possibilities are $(10,3)$ and
$(-10,-3)$, and substitution verifies both. $\square$
-/

namespace Bariz.Turkey.MO1997.P1

public theorem solution (x y : ℤ) :
    5 * x ^ 2 - 6 * x * y + 7 * y ^ 2 = 383 ↔
      (x = 10 ∧ y = 3) ∨ (x = -10 ∧ y = -3) := by
  constructor
  · intro h
    have e : (5 * x - 3 * y) ^ 2 + 26 * y ^ 2 = 1915 := by linarith
    have bound : -8 ≤ y ∧ y ≤ 8 := by
      constructor <;> by_contra! bad <;> nlinarith [sq_nonneg (5 * x - 3 * y)]
    have d : (3 : ℤ) ∣ y := by
      change ((3 : ℕ) : ℤ) ∣ y
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      apply (by decide +kernel : ∀ a b : ZMod 3, 5 * a ^ 2 - 6 * a * b + 7 * b ^ 2 = 383 →
        b = 0) x
      simpa using congrArg (Int.cast : ℤ → ZMod 3) h
    have o : ¬ (2 : ℤ) ∣ y := by
      rintro ⟨t, rfl⟩
      apply (by decide +kernel : ∀ a b : ZMod 4,
        5 * a ^ 2 - 6 * a * (2 * b) + 7 * (2 * b) ^ 2 ≠ 383) x t
      simpa using congrArg (Int.cast : ℤ → ZMod 4) h
    have sq : y ^ 2 = 9 := by
      rcases (show y = 3 ∨ y = -3 by omega) with rfl | rfl <;> decide
    have eq : (5 * x - 3 * y) ^ 2 = 41 ^ 2 := by linarith
    have := sq_eq_sq_iff_eq_or_eq_neg.mp eq
    omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

end Bariz.Turkey.MO1997.P1
