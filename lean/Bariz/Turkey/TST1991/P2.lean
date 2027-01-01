module

public import Mathlib.Data.Nat.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Turkey Team Selection Test 1991, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h396476p2204770)

## Restatement

Prove that the equation
$$
a^2+b^2+c^2+d^2=a^2b^2c^2d^2
$$
has no solution in positive integers.

## Solution

Every square is $0$ or $1$ modulo $4$. If all four numbers were odd,
the sum would be $0$ modulo $4$ and the product would be $1$.
Thus at least one number is even. The product is then divisible by $4$,
so the number of odd squares must be a multiple of $4$. It must be zero.

All four squares are therefore at least $4$. For $x,y\ge4$ we have
$xy\ge4x$ and $xy\ge4y$, so $xy\ge2(x+y)>x+y$. Applying this
inequality three times gives
$$
a^2+b^2+c^2+d^2<a^2b^2+c^2d^2<a^2b^2c^2d^2,
$$
a contradiction. $\square$
-/

namespace Bariz.Turkey.TST1991.P2

private lemma residues : ∀ a b c d : ZMod 4,
    a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = a ^ 2 * b ^ 2 * c ^ 2 * d ^ 2 →
    a ^ 2 = 0 ∧ b ^ 2 = 0 ∧ c ^ 2 = 0 ∧ d ^ 2 = 0 := by decide +kernel

private lemma lower {x : ℕ} (hx : 0 < x) (h : (x : ZMod 4) ^ 2 = 0) : 4 ≤ x ^ 2 := by
  apply Nat.le_of_dvd (pow_pos hx _)
  exact (ZMod.natCast_eq_zero_iff _ _).mp (by simpa using h)

private lemma pair {x y : ℕ} (hx : 4 ≤ x) (hy : 4 ≤ y) :
    x + y < x * y ∧ 4 ≤ x * y := by
  have four_x := Nat.mul_le_mul_left x hy
  have four_y := Nat.mul_le_mul_right y hx
  omega

public theorem solution {a b c d : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 ≠ a ^ 2 * b ^ 2 * c ^ 2 * d ^ 2 := by
  intro h
  have e := congrArg (Nat.cast : ℕ → ZMod 4) h
  push_cast at e
  obtain ⟨ra, rb, rc, rd⟩ := residues _ _ _ _ e
  obtain ⟨ab, hab⟩ := pair (lower ha ra) (lower hb rb)
  obtain ⟨cd, hcd⟩ := pair (lower hc rc) (lower hd rd)
  rw [add_assoc _ (c ^ 2), mul_assoc _ (c ^ 2)] at h
  exact (lt_trans (Nat.add_lt_add ab cd) (pair hab hcd).1).ne h

end Bariz.Turkey.TST1991.P2
