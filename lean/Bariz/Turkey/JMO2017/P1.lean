module

public import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Turkey Junior Mathematical Olympiad 2017, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1560944p9543530)

## Restatement

Find all triples of positive integers $(a,b,c)$ for which $3^a+3^b+3^c$
is a perfect square.

## Solution

**Answer.** $a=b=c=2t+1$ for any nonnegative integer $t$.

Modulo $8$, each power of $3$ is $1$ or $3$ according as its exponent
is even or odd. An odd square is $1$ modulo $8$, so all three exponents
must be odd.

Put $m=\min(a,b,c)=2t+1$. If the sum is $x^2$, then $3^t\mid x$, and
$$
(x/3^t)^2=3(3^{a-m}+3^{b-m}+3^{c-m}).
$$
The square on the left is divisible by $3$, hence by $9$. The sum in
parentheses is therefore divisible by $3$. Modulo $3$ it counts the
exponents equal to $m$, so all three are equal. Conversely, such a triple
gives the square $(3^{t+1})^2$. $\square$
-/

namespace Bariz.Turkey.JMO2017.P1

private lemma residues (n : ℕ) : 3 ^ n % 8 = 1 ∧ n % 2 = 0 ∨
    3 ^ n % 8 = 3 ∧ n % 2 = 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> omega

private lemma squareMod (x : ℕ) : x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4 := by
  rw [Nat.pow_mod]
  have h := Nat.mod_lt x (by decide : 0 < 8)
  interval_cases x % 8 <;> decide

private lemma countMin (a m : ℕ) (h : m ≤ a) :
    3 ^ (a - m) % 3 = if a = m then 1 else 0 := by
  split
  · subst a
    simp
  · obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (show a - m ≠ 0 by omega)
    rw [hr, pow_succ, Nat.mul_mod_left]

public theorem solution (a b c : ℕ) :
    IsSquare ((3 : ℕ) ^ a + 3 ^ b + 3 ^ c) ↔ ∃ t : ℕ, a = 2 * t + 1 ∧ b = a ∧ c = a := by
  constructor
  · rintro ⟨x, hx⟩
    rw [← sq] at hx
    let m := min a (min b c)
    have odd : m % 2 = 1 := by
      have h := squareMod x
      rw [← hx] at h
      have := residues a
      have := residues b
      have := residues c
      unfold m
      omega
    obtain ⟨t, ht⟩ : ∃ t, m = 2 * t + 1 := ⟨m / 2, by omega⟩
    have ma : m ≤ a := min_le_left _ _
    have mb : m ≤ b := le_trans (min_le_right _ _) (min_le_left _ _)
    have mc : m ≤ c := le_trans (min_le_right _ _) (min_le_right _ _)
    let s : ℕ := 3 ^ (a - m) + 3 ^ (b - m) + 3 ^ (c - m)
    have e : (3 ^ t) ^ 2 * (3 * s) = x ^ 2 := by
      rw [← mul_assoc, ← pow_mul, mul_comm t, ← pow_succ, ← ht, ← hx]
      unfold s
      simp only [mul_add, ← pow_add, Nat.add_sub_of_le ma, Nat.add_sub_of_le mb,
        Nat.add_sub_of_le mc]
    obtain ⟨y, rfl⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
      (show (3 ^ t) ^ 2 ∣ x ^ 2 from ⟨3 * s, e.symm⟩)
    rw [mul_pow] at e
    have hy := Nat.eq_of_mul_eq_mul_left
      (Nat.pow_pos (Nat.pow_pos (by decide)) : 0 < (3 ^ t : ℕ) ^ 2) e
    obtain ⟨z, rfl⟩ := Nat.prime_three.dvd_of_dvd_pow (show 3 ∣ y ^ 2 from ⟨s, hy.symm⟩)
    have hs : s % 3 = 0 := Nat.mod_eq_zero_of_dvd ⟨z ^ 2,
      Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) (hy.trans (by ring))⟩
    unfold s at hs
    have ca := countMin a m ma
    have cb := countMin b m mb
    have cc := countMin c m mc
    have he : m = a ∨ m = b ∨ m = c := by unfold m; omega
    refine ⟨t, ?_⟩
    split_ifs at ca cb cc <;> omega
  · rintro ⟨t, rfl, rfl, rfl⟩
    refine ⟨3 ^ (t + 1), ?_⟩
    rw [pow_succ, pow_succ, mul_comm 2 t, pow_mul]
    ring

end Bariz.Turkey.JMO2017.P1
