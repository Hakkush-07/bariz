module

public import Mathlib.NumberTheory.Divisors
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Linarith

/-!
# Turkey Mathematical Olympiad 2020, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2479379p20801874)

## Restatement

Let $p$ be a prime such that $2p^2+2p+1$ divides $28^p-1$.
Find all possible values of the number of positive divisors of
$2p^2+2p+1$.

## Solution

**Answer.** $2$. Indeed, $p=7$ gives the prime $113$, which divides
$28^7-1$.

Put $N=2p^2+2p+1$. Clearly $p=2$ does not work, so $p$ is odd.
Let $q$ be a prime divisor of $N$. Since $N$ is odd and
$N\equiv1$ or $2\pmod3$, we have $q\ne2,3$.

The order of $28$ modulo $q$ divides $p$. It cannot equal $1$ since
then $q\mid27$. Hence the order is $p$, so $p\mid q-1$.
As $q-1$ is even, $2p\mid q-1$. Thus every prime divisor of $N$
is at least $2p+1$. But $N<(2p+1)^2$, so $N$ is prime. $\square$
-/

namespace Bariz.Turkey.MO2020.P4

private lemma lower {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h : 2 * p ^ 2 + 2 * p + 1 ∣ 28 ^ p - 1)
    (d : q ∣ 2 * p ^ 2 + 2 * p + 1) : 2 * p + 1 ≤ q := by
  have p2 : p ≠ 2 := by rintro rfl; exact (by decide : ¬13 ∣ 28 ^ 2 - 1) h
  have q2 : q ≠ 2 := by rintro rfl; omega
  have q3 : q ≠ 3 := by
    rintro rfl
    have nz : ∀ a : ZMod 3, 2 * a ^ 2 + 2 * a + 1 ≠ 0 := by decide
    apply nz p
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ 3).mpr d
  have : Fact q.Prime := ⟨hq⟩
  have pow : (28 : ZMod q) ^ p = 1 := by
    have eq := (ZMod.natCast_eq_zero_iff _ q).mpr (d.trans h)
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide : 0 < 28))] at eq
    exact_mod_cast sub_eq_zero.mp eq
  have ord : orderOf (28 : ZMod q) = p := by
    rcases (Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one pow) with one | e
    · have dvd : q ∣ 27 := by
        rw [← ZMod.natCast_eq_zero_iff]
        calc
          ((27 : ℕ) : ZMod q) = 28 - 1 := by norm_num
          _ = 0 := sub_eq_zero.mpr (orderOf_eq_one_iff.mp one)
      exact (q3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp
        (hq.dvd_of_dvd_pow (n := 3) dvd))).elim
    · exact e
  have ne : (28 : ZMod q) ≠ 0 := by
    intro zero
    simp [zero, zero_pow hp.ne_zero] at pow
  have divides := ZMod.orderOf_dvd_card_sub_one ne
  rw [ord] at divides
  have even : 2 ∣ q - 1 := by
    have := (Nat.Prime.mod_two_eq_one_iff_ne_two hq).mpr q2
    omega
  have cop := (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm p2)
  have := hq.pos
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hq.one_lt) (cop.mul_dvd_of_dvd_of_dvd even divides)
  omega

public theorem prime {p : ℕ} (hp : p.Prime)
    (h : 2 * p ^ 2 + 2 * p + 1 ∣ 28 ^ p - 1) : Nat.Prime (2 * p ^ 2 + 2 * p + 1) := by
  let N := 2 * p ^ 2 + 2 * p + 1
  have large : 1 < N := by unfold N; have := hp.pos; omega
  have le := lower hp (Nat.minFac_prime large.ne') h (Nat.minFac_dvd N)
  by_contra bad
  have small := Nat.minFac_sq_le_self (by omega : 0 < N) bad
  have := Nat.pow_le_pow_left le 2
  unfold N at *
  nlinarith [hp.pos]

public theorem solution :
    {d : ℕ | ∃ p : ℕ, p.Prime ∧ 2 * p ^ 2 + 2 * p + 1 ∣ 28 ^ p - 1 ∧
      (2 * p ^ 2 + 2 * p + 1).divisors.card = d} = {2} := by
  ext d
  constructor
  · rintro ⟨p, hp, h, rfl⟩
    rw [(prime hp h).divisors, Finset.card_pair (prime hp h).ne_one.symm]
    rfl
  · rintro rfl
    refine ⟨7, by decide, by decide, ?_⟩
    rw [(prime (by decide : Nat.Prime 7) (by decide)).divisors]
    decide

end Bariz.Turkey.MO2020.P4
