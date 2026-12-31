module

public import Mathlib.Data.Nat.Factorial.Basic

import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Turkey JBMO Team Selection Test 2024, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3319000p30687788)

## Restatement

Find all positive integers $n$ for which
$$
\frac{2^{n!}-1}{2^n-1}
$$
is the square of an integer.

## Solution

**Answer.** $1,2,3$.

The first three values of the quotient are $1,1,9$. Let $n\ge 4$ and
write $n!=2m$. Then $n\mid m$ since $(n-1)!$ is even. Also $m$ is even
since $4\mid n!$. Hence
$$
\frac{2^{n!}-1}{2^n-1}=(2^m+1)\cdot\frac{2^m-1}{2^n-1}
$$
is a product of two integers. Any common divisor divides both $2^m+1$
and $2^m-1$, so it divides $2$. Both numbers are odd, so the factors are
coprime. If the quotient were a square, $2^m+1$ would be a square as well.
But it lies strictly between the squares of $2^{m/2}$ and $2^{m/2}+1$.
$\square$
-/

namespace Bariz.Turkey.JTST2024.P5

/-- The square root can be taken nonnegative. Clearing the denominator
avoids any use of rounded division. -/
@[expose] public def IsSolution (n : ℕ) : Prop :=
  ∃ x : ℕ, 2 ^ n.factorial - 1 = x ^ 2 * (2 ^ n - 1)

lemma odd_neighbors (m : ℕ) (hm : 0 < m) : (2 ^ m + 1).Coprime (2 ^ m - 1) := by
  let d := Nat.gcd (2 ^ m + 1) (2 ^ m - 1)
  have a : d ∣ 2 ^ m + 1 := Nat.gcd_dvd_left _ _
  have b : d ∣ 2 ^ m - 1 := Nat.gcd_dvd_right _ _
  have big := Nat.one_lt_two_pow hm.ne'
  have two : d ∣ 2 := by
    simpa only [show 2 ^ m + 1 - (2 ^ m - 1) = 2 by omega] using Nat.dvd_sub a b
  have d2 := Nat.le_of_dvd (by decide) two
  change d = 1
  have evenPow : 2 ∣ 2 ^ m := dvd_pow_self _ hm.ne'
  have pos := Nat.pos_of_dvd_of_pos two (by decide)
  by_contra h
  rw [show d = 2 by omega] at a
  omega

lemma not_square {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (even : 2 ∣ m) (dvd : n ∣ m)
    (fac : n.factorial = 2 * m) : ¬IsSolution n := by
  rintro ⟨x, hx⟩
  obtain ⟨q, eq⟩ := (Nat.pow_sub_one_dvd_pow_sub_one_iff (a := 2) (by decide)).mpr dvd
  have prod : (2 ^ m + 1) * q = x ^ 2 := by
    apply Nat.mul_right_cancel (Nat.sub_pos_of_lt (Nat.one_lt_two_pow hn.ne'))
    rw [← hx, fac, mul_comm 2 m, pow_mul, mul_assoc, mul_comm q, ← eq]
    have big := Nat.one_lt_two_pow hm.ne'
    rw [Nat.mul_sub]
    have ident : (2 ^ m + 1) * 2 ^ m = (2 ^ m) ^ 2 + 2 ^ m := by ring
    rw [ident, mul_one]
    omega
  have cop := Nat.Coprime.of_dvd_right (show q ∣ 2 ^ m - 1 from ⟨_, eq.trans (mul_comm _ _)⟩)
    (odd_neighbors m hm)
  obtain ⟨y, hy⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr cop.gcd_eq_one) prod
  obtain ⟨t, rfl⟩ := even
  rw [mul_comm 2 t, pow_mul] at hy
  have pos : 0 < 2 ^ t := Nat.pow_pos (by decide)
  rcases le_or_gt y (2 ^ t) with small | large
  · nlinarith
  · have : 2 ^ t + 1 ≤ y := large
    nlinarith

public theorem solution (n : ℕ) (hn : 0 < n) :
    IsSolution n ↔ n = 1 ∨ n = 2 ∨ n = 3 := by
  constructor
  · intro sq
    by_contra! h
    have four : 4 ≤ n := by omega
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    obtain ⟨t, ht⟩ := Nat.dvd_factorial (by decide : 0 < 2) (show 2 ≤ k by omega)
    have fac : (k + 1).factorial = 2 * ((k + 1) * t) := by
      rw [Nat.factorial_succ, ht]
      ring
    have fourDvd := Nat.dvd_factorial (by decide : 0 < 4) four
    rw [fac] at fourDvd
    have pos := Nat.factorial_pos (k + 1)
    exact not_square (m := (k + 1) * t) hn (by omega) (by omega) (dvd_mul_right _ _) fac sq
  · rintro (rfl | rfl | rfl)
    · exact ⟨1, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨3, by decide⟩

end Bariz.Turkey.JTST2024.P5
