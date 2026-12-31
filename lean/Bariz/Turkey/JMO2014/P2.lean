module

public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum.Prime

/-!
# Turkey Junior Mathematical Olympiad 2014, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h614164p3654328)

## Restatement

Find the smallest possible number of distinct prime divisors of $19^{4n}+4$
as $n$ ranges over the positive integers.

## Solution

**Answer.** $3$.

Put $x=19^n$ and factor
$$
x^4+4=(x^2+2x+2)(x^2-2x+2).
$$
Both factors are odd. A common prime divisor would divide their difference
$4x$, hence also $x$, and then it would divide $2$. Thus the factors are
relatively prime.

Both factors are $2$ modulo $19$. Neither can be a power of $5$, since
$5^9\equiv1\pmod{19}$ but $2^9\equiv-1\pmod{19}$. Hence they supply two
distinct prime divisors other than $5$. Also $5\mid x^4+4$ since
$19\equiv-1\pmod5$.

Finally $19^4+4=5^2\cdot13\cdot401$, with $13,401$ both prime, so the
bound is attained. $\square$
-/

namespace Bariz.Turkey.JMO2014.P2

open Finset

private lemma otherPrime {a : ℕ} (ha : a ≡ 2 [MOD 19]) :
    ∃ p : ℕ, p.Prime ∧ p ∣ a ∧ p ≠ 5 := by
  have ne : a ≠ 0 := by rintro rfl; exact (by decide : ¬0 ≡ 2 [MOD 19]) ha
  by_contra! only
  have eq : a = 5 ^ a.factorization 5 := by
    refine (Nat.prod_primeFactors_pow_factorization ne).trans (prod_eq_single 5 ?_ ?_)
    · intro p hp h
      obtain ⟨prime, dvd, _⟩ := Nat.mem_primeFactors.mp hp
      exact (h (only p prime dvd)).elim
    · intro h
      have nd : ¬5 ∣ a := fun d => h (Nat.mem_primeFactors.mpr ⟨by decide, d, ne⟩)
      rw [Nat.factorization_eq_zero_of_not_dvd nd, pow_zero]
  have h : a ^ 9 ≡ 1 [MOD 19] := by
    rw [eq, ← pow_mul, mul_comm, pow_mul]
    simpa using (show 5 ^ 9 ≡ 1 [MOD 19] by decide).pow (a.factorization 5)
  exact (by decide : ¬2 ^ 9 ≡ 1 [MOD 19]) ((ha.pow 9).symm.trans h)

private lemma lower (n : ℕ) (hn : 0 < n) : 3 ≤ (19 ^ (4 * n) + 4).primeFactors.card := by
  let x := 19 ^ n
  let a := x ^ 2 + 2 * x + 2
  let b := (x - 1) ^ 2 + 1
  have pos : 0 < x := pow_pos (by decide) _
  have xm : x ≡ 0 [MOD 19] := Nat.modEq_zero_iff_dvd.mpr (dvd_pow_self _ hn.ne')
  have ym : x - 1 ≡ 18 [MOD 19] := by unfold Nat.ModEq at *; omega
  have ma : a ≡ 2 [MOD 19] :=
    ((xm.pow 2).add ((Nat.ModEq.refl 2).mul xm)).add_right 2
  have mb : b ≡ 2 [MOD 19] := ((ym.pow 2).add_right 1).trans (by decide)
  obtain ⟨p, hp, dp, np⟩ := otherPrime ma
  obtain ⟨q, hq, dq, nq⟩ := otherPrime mb
  have plus : a = b + 4 * x := by
    unfold a b
    have h : x - 1 + 1 = x := by omega
    nlinarith [congrArg (fun t : ℕ => t ^ 2) h]
  have fact : 19 ^ (4 * n) + 4 = a * b := by
    rw [mul_comm, pow_mul]
    change x ^ 4 + 4 = a * b
    have e : a * a = x ^ 4 + 4 + a * (4 * x) := by unfold a; ring
    exact Nat.add_right_cancel (by rw [← e, ← Nat.mul_add, ← plus])
  have odd : ¬2 ∣ a := by
    have h' : x ^ 2 % 2 = 1 :=
      Nat.odd_iff.mp (((Nat.odd_iff.mpr (by decide : 19 % 2 = 1)).pow (n := n)).pow)
    unfold a
    omega
  have ne : p ≠ q := by
    rintro rfl
    have d := (Nat.dvd_add_iff_right dq).mpr (plus ▸ dp : p ∣ b + 4 * x)
    have d2 : p ∣ 2 := by
      rcases hp.dvd_mul.mp d with d | d
      · exact hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from d)
      · exact (Nat.dvd_add_iff_right (d.trans (dvd_add
          (dvd_pow_self _ (by decide : 2 ≠ 0)) (dvd_mul_of_dvd_right (dvd_refl x) 2)))).mpr dp
    have eq := ((Nat.dvd_prime Nat.prime_two).mp d2).resolve_left hp.ne_one
    exact odd (eq ▸ dp)
  have d5 : 5 ∣ 19 ^ (4 * n) + 4 := by
    rw [pow_mul]
    have h := (show 19 ^ 4 ≡ 1 [MOD 5] by decide).pow n
    rw [one_pow] at h
    exact Nat.modEq_zero_iff_dvd.mp ((h.add_right 4).trans (by decide))
  rw [fact] at d5 ⊢
  have nz : a * b ≠ 0 := by unfold a b; positivity
  exact two_lt_card_iff.mpr ⟨p, q, 5,
    Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_of_dvd_left dp _, nz⟩,
    Nat.mem_primeFactors.mpr ⟨hq, dvd_mul_of_dvd_right dq _, nz⟩,
    Nat.mem_primeFactors.mpr ⟨by decide, d5, nz⟩, ne, np, nq⟩

public theorem solution : (∀ n : ℕ, 0 < n → 3 ≤ (19 ^ (4 * n) + 4).primeFactors.card) ∧
    ∃ n : ℕ, 0 < n ∧ (19 ^ (4 * n) + 4).primeFactors.card = 3 := by
  refine ⟨lower, 1, by decide, ?_⟩
  rw [show 19 ^ (4 * 1) + 4 = 5 ^ 2 * 13 * 401 by decide,
    Nat.primeFactors_mul (by decide) (by decide), Nat.primeFactors_mul (by decide) (by decide),
    Nat.primeFactors_prime_pow (by decide) (by decide),
    Nat.Prime.primeFactors (by decide : Nat.Prime 13),
    Nat.Prime.primeFactors (by norm_num : Nat.Prime 401)]
  decide

end Bariz.Turkey.JMO2014.P2
