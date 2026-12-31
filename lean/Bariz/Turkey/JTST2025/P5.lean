module

public import Mathlib.Data.Nat.Prime.Basic

import Mathlib.Tactic.Linarith

/-!
# Turkey JBMO Team Selection Test 2025, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3566371p34801436)

## Restatement

Find all positive integers $n$ for which there exist positive integers $k,\ell$
such that
$$
(2n^2+4n-1)^k=(3n+4)^\ell.
$$

## Solution

**Answer.** $n=7$.

**Claim.** Suppose $0<a<b$ are integers and $a^r=b^s$ for positive integers $r,s$.
Then $a\mid b$.

*Proof.* We have $r>s$, since otherwise $a^r\le a^s<b^s$. Hence $a^s\mid a^r=b^s$.
Comparing the exponents of each prime gives $a\mid b$. $\square$

For $n=1$ this would give $5\mid7$, which is impossible. For $n\ge2$,
put $A=2n^2+4n-1$ and $B=3n+4$. Since $A-B=2n^2+n-5>0$, we have $B\mid A$.
The identity
$$
9A+25=B(6n+4)
$$
now gives $B\mid25$. Since $B>5$, we must have $B=25$, so $n=7$.

Conversely, $n=7$ gives $A=125$ and $B=25$, and $125^2=25^3$. $\square$
-/

namespace Bariz.Turkey.JTST2025.P5

/-- When two positive integers have a common positive power, the smaller
one divides the larger one. -/
lemma smaller_dvd_of_pow_eq {a b r s : ℕ} (ha : 0 < a) (lt : a < b) (hs : 0 < s)
    (eq : a ^ r = b ^ s) : a ∣ b := by
  have exp : s < r := by
    by_contra! le
    exact eq.not_lt ((Nat.pow_le_pow_right ha le).trans_lt (Nat.pow_lt_pow_left lt hs.ne'))
  apply (Nat.pow_dvd_pow_iff hs.ne').mp
  rw [← eq]
  exact Nat.pow_dvd_pow a exp.le

/-- Eliminate the quadratic term to obtain a constant divisible by $3n+4$. -/
lemma divides_twenty_five {n : ℕ} (hn : 0 < n) (div : 3 * n + 4 ∣ 2 * n ^ 2 + 4 * n - 1) :
    3 * n + 4 ∣ 25 := by
  have identity : 9 * (2 * n ^ 2 + 4 * n - 1) + 25 = (3 * n + 4) * (6 * n + 4) := by
    linarith only [Nat.sub_add_cancel (by omega : 1 ≤ 2 * n ^ 2 + 4 * n)]
  apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right div 9)).mpr
  rw [identity]
  exact Nat.dvd_mul_right _ _

public theorem solution (n : ℕ) (hn : 0 < n) :
    (∃ k ℓ : ℕ, 0 < k ∧ 0 < ℓ ∧ (2 * n ^ 2 + 4 * n - 1) ^ k = (3 * n + 4) ^ ℓ) ↔
      n = 7 := by
  constructor
  · rintro ⟨k, ℓ, hk, hl, eq⟩
    by_cases one : n = 1
    · subst n
      have bad : 5 ∣ 7 := smaller_dvd_of_pow_eq (by decide) (by decide) hl eq
      exact absurd bad (by decide)
    have lt : 3 * n + 4 < 2 * n ^ 2 + 4 * n - 1 := by
      have := Nat.pow_le_pow_left (by omega : 2 ≤ n) 2
      omega
    have div := smaller_dvd_of_pow_eq (by omega) lt hk eq.symm
    have dvd25 := divides_twenty_five hn div
    have not_dvd_five : ¬ (3 * n + 4 ∣ 5) :=
      Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    have base : 3 * n + 4 = 25 :=
      Nat.eq_prime_pow_of_dvd_least_prime_pow (k := 1) Nat.prime_five not_dvd_five dvd25
    omega
  · rintro rfl
    exact ⟨2, 3, by decide, by decide, by decide⟩

end Bariz.Turkey.JTST2025.P5
