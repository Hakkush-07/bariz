module

public import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Tactic.Linarith

/-!
# Akdeniz University Mathematical Olympiad 1997, High School 2, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1191667p5815250)

## Restatement

Prove that the equation $15x^2-7y^2=9$ has no solutions in integers.

## Solution

The wording in the archive is ambiguous. We show that no integer pair works.

Reducing modulo $3$ gives $3\mid y$. Write $y=3b$. Then $5x^2-21b^2=3$,
so $3\mid x$ as well. Writing $x=3a$ and dividing by $3$ once more gives
$$
15a^2-7b^2=1.
$$
This requires $b^2\equiv2\pmod3$, which is impossible. $\square$
-/

namespace Bariz.Turkey.Akdeniz1997.P2_1

private lemma square_mod_three (x : ℤ) :
    (3 ∣ x ∧ x ^ 2 % 3 = 0) ∨ x ^ 2 % 3 = 1 := by
  simp only [sq, Int.mul_emod x x]
  have h : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases h with h | h | h
  · exact .inl ⟨Int.dvd_of_emod_eq_zero h, by rw [h]; decide⟩
  · exact .inr (by rw [h]; decide)
  · exact .inr (by rw [h]; decide)

public theorem solution (x y : ℤ) : 15 * x ^ 2 - 7 * y ^ 2 ≠ 9 := by
  intro eq
  obtain ⟨b, rfl⟩ : (3 : ℤ) ∣ y := by have := square_mod_three y; omega
  have eq' : 5 * x ^ 2 - 21 * b ^ 2 = 3 := by linarith
  obtain ⟨a, rfl⟩ : (3 : ℤ) ∣ x := by have := square_mod_three x; omega
  have final : 15 * a ^ 2 - 7 * b ^ 2 = 1 := by linarith
  have := square_mod_three b
  omega

end Bariz.Turkey.Akdeniz1997.P2_1
