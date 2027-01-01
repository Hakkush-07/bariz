module

public import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Turkey Mathematical Olympiad 2009, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h364542p2003320)

## Restatement

Find all primes $p$ for which $p^3-4p+9$ is a perfect square.

## Solution

**Answer.** $2,7,11$.

Write $x^2=p^3-4p+9$. Since $p\mid(x-3)(x+3)$, we can choose the
sign of $x$ so that $x=kp+3$ for an integer $k$. Substitution gives
$$
p(p-k^2)=6k+4.
$$
For $p\ge17$ we get $p\mid3k+2$. This number is nonzero, so
$$
p^2\le |p(3k+2)|=|3x-9+2p|\le3|x|+9+2p.
$$
But $x^2<p^3<p^4/16$ and $9+2p<p^2/4$, a contradiction.

For $p=2,3,5,7,11,13$ the values are $9,24,114,324,1296,2154$,
respectively. Only $9,324,1296$ are squares. $\square$
-/

namespace Bariz.Turkey.MO2009.P1

private lemma large {p x : ℤ} (prime : Prime p) (big : 17 ≤ p)
    (eq : x ^ 2 = p ^ 3 - 4 * p + 9) (hd : p ∣ x - 3) : False := by
  obtain ⟨k, hk⟩ := hd
  have e : p * (p - k ^ 2) = 6 * k + 4 := by
    apply mul_left_cancel₀ prime.ne_zero
    have hx : x = p * k + 3 := by omega
    rw [hx] at eq
    nlinarith only [eq]
  have dvd : p ∣ 2 * (3 * k + 2) := ⟨p - k ^ 2, by linarith⟩
  have d := (prime.dvd_mul.mp dvd).resolve_left
    (fun h => by have := Int.le_of_dvd (by decide) h; omega)
  have bound : p ≤ 3 * k + 2 ∨ p ≤ -(3 * k + 2) := by
    by_cases pos : 0 < 3 * k + 2
    · exact .inl (Int.le_of_dvd pos d)
    · exact .inr (Int.le_of_dvd (by omega) (by rw [dvd_neg]; exact d))
  have pos : 0 ≤ p := by omega
  have s : 16 * x ^ 2 < p ^ 4 := by
    nlinarith only [eq, big, mul_nonneg (show 0 ≤ p - 16 by omega) (pow_nonneg pos 3)]
  have t : 4 * x < p ^ 2 ∧ -(4 * x) < p ^ 2 := by
    constructor <;> by_contra! h <;>
      nlinarith only [s, mul_self_le_mul_self (sq_nonneg p) h]
  rcases bound with h | h <;>
    nlinarith [mul_le_mul_of_nonneg_left h pos, sq_nonneg (p - 17)]

public theorem solution {p : ℕ} (hp : p.Prime) :
    (∃ x : ℤ, x ^ 2 = (p : ℤ) ^ 3 - 4 * p + 9) ↔ p = 2 ∨ p = 7 ∨ p = 11 := by
  constructor
  · rintro ⟨x, eq⟩
    have h := Nat.prime_iff_prime_int.mp hp
    have small : p < 17 := by
      by_contra! big
      have d : (p : ℤ) ∣ (x - 3) * (x + 3) := ⟨p ^ 2 - 4, by nlinarith⟩
      rcases h.dvd_mul.mp d with hd | hd
      · exact large h (by omega) eq hd
      · exact large (x := -x) h (by omega) (by simpa using eq)
          (by rw [show -x - 3 = -(x + 3) by ring]; rw [dvd_neg]; exact hd)
    have he : x.natAbs ^ 2 + 4 * p = p ^ 3 + 9 := by
      have ht : (x.natAbs : ℤ) ^ 2 + 4 * p = (p : ℤ) ^ 3 + 9 := by
        rw [Int.natCast_natAbs, sq_abs]
        linarith
      exact_mod_cast ht
    generalize x.natAbs = y at he
    have := hp.two_le
    interval_cases p <;> norm_num at he ⊢ <;> norm_num at hp
    · rcases le_or_gt y 4 with e | e <;> nlinarith
    · rcases le_or_gt y 10 with e | e <;> nlinarith
    · rcases le_or_gt y 46 with e | e <;> nlinarith
  · rintro (rfl | rfl | rfl)
    · exact ⟨3, by decide⟩
    · exact ⟨18, by decide⟩
    · exact ⟨36, by decide⟩

end Bariz.Turkey.MO2009.P1
