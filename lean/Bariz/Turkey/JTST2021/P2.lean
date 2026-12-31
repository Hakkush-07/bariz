module

public import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Turkey JBMO Team Selection Test 2021, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2570833p22068076)

## Restatement

For which positive integers $n$ is there a nonintegral rational number $x$
such that $x^n+(x+1)^n$ is an integer?

## Solution

All odd $n$ work, since we can take $x=-1/2$.

Suppose $n$ is even and write $x=a/b$ in lowest terms, with $b>1$. Then
$$
b^n\mid a^n+(a+b)^n.
$$
Reducing modulo $b$, we have $b\mid2a^n$, so $b=2$. Now $a$ and $a+2$
are odd and $n\ge2$. Thus $4$ divides the sum of two odd squares,
which is impossible modulo $4$. $\square$
-/

namespace Bariz.Turkey.JTST2021.P2

private lemma denominator {n : ℕ} (hn : 0 < n) {x : ℚ} (hx : x.den ≠ 1)
    (div : (x.den : ℤ) ^ n ∣ x.num ^ n + (x.num + x.den) ^ n) : x.den = 2 := by
  have a : x.num ≡ x.num + x.den [ZMOD x.den] := by
    rw [Int.modEq_iff_dvd, add_sub_cancel_left]
  have d := Int.modEq_zero_iff_dvd.mpr ((dvd_pow_self (x.den : ℤ) hn.ne').trans div)
  have e := ((Int.ModEq.refl (x.num ^ n)).add (a.pow n)).trans d
  rw [← two_mul, Int.modEq_zero_iff_dvd, Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_pow] at e
  have b : x.den ∣ 2 := (x.reduced.symm.pow_right n).dvd_of_dvd_mul_right e
  have le := Nat.le_of_dvd (by decide : 0 < 2) b
  have := x.den_pos
  omega

private lemma odd_squares {a b : ℤ} (ha : Odd a) (hb : Odd b) : ¬4 ∣ a ^ 2 + b ^ 2 := by
  obtain ⟨u, rfl⟩ := ha
  obtain ⟨v, rfl⟩ := hb
  rintro ⟨t, ht⟩
  have e : 2 = 4 * (t - (u ^ 2 + u + v ^ 2 + v)) := by linarith
  omega

public theorem solution (n : ℕ) (hn : 0 < n) :
    (∃ x : ℚ, (¬∃ a : ℤ, x = a) ∧ ∃ t : ℤ, x ^ n + (x + 1) ^ n = t) ↔ Odd n := by
  constructor
  · rintro ⟨x, ne, t, h⟩
    have hx : x.den ≠ 1 := fun e => ne ⟨x.num, (Rat.intCast_num_of_den_eq_one e).symm⟩
    have div : (x.den : ℤ) ^ n ∣ x.num ^ n + (x.num + x.den) ^ n := by
      refine ⟨t, ?_⟩
      have d : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
      rw [← x.num_div_den, div_add_one d, div_pow, div_pow, ← add_div,
        div_eq_iff (pow_ne_zero n d)] at h
      rw [mul_comm]
      exact_mod_cast h
    have b := denominator hn hx div
    rw [b] at div
    have odd : Odd x.num := by
      have red := x.reduced
      rw [b] at red
      rw [Int.odd_iff]
      by_contra hmod
      have even : 2 ∣ x.num.natAbs := by
        rw [← Int.natCast_dvd]
        omega
      have both := Nat.dvd_gcd even (dvd_refl 2)
      rw [red.gcd_eq_one] at both
      omega
    by_contra he
    obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.mp he
    have four : (4 : ℤ) ∣ (2 : ℤ) ^ n := pow_dvd_pow _ (show 2 ≤ n by omega)
    have dd := four.trans div
    rw [hm, ← two_mul, mul_comm 2 m, pow_mul, pow_mul] at dd
    exact odd_squares odd.pow (show Odd (x.num + (↑(2 : ℕ) : ℤ)) by
      rw [Int.odd_iff] at odd ⊢
      omega).pow dd
  · intro odd
    refine ⟨-(1 / 2), ?_, 0, ?_⟩
    · rintro ⟨a, ha⟩
      have e : (-1 : ℤ) = 2 * a := by
        exact_mod_cast (show (-1 : ℚ) = 2 * a by linarith)
      omega
    · rw [show -(1 / 2 : ℚ) + 1 = 1 / 2 by norm_num, odd.neg_pow]
      simp

end Bariz.Turkey.JTST2021.P2
