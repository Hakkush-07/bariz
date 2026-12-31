module

public import Mathlib.Data.Nat.Factorial.Basic

import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.NatSqrt

/-!
# Turkey Team Selection Test 2024, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3279866p30201233)

## Restatement

Find all positive integer pairs $(a,b)$ for which
$$
\frac{10^{a!}-3^b+1}{2^a}
$$
is the square of an integer.

## Solution

**Answer.** $(1,1)$ and $(1,2)$.

Write $10^{a!}+1=3^b+2^a x^2$. Modulo $3$ we get $2^a x^2\equiv 2$, so $a$
is odd. For $a=1$ the two possible values $b=1,2$ both work. For $a=3$ we
have $b\le 12$. Checking these twelve values gives no square.

### Solution 1

Let $a\ge4$ and write $N=a!$. Since $16\mid 3^b-1$, write $b=2^\alpha t$
with $t$ odd and $\alpha\ge2$. Factoring by repeated differences of squares,
we get $3^b-1=2^{\alpha+2}u$, where
$$
u=\frac{3^t-1}{2}\cdot\frac{3^t+1}{4}
\prod_{j=1}^{\alpha-1}\frac{3^{2^jt}+1}{2}
$$
is odd.

We have $\alpha<N-4$. Otherwise $b\ge2^{N-4}>3N$ since $N\ge24$,
so $3^b>10^N+1$. Hence the exponent of $2$ in $2^ax^2$ is $\alpha+2$.
Since $a$ is odd, $\alpha$ is odd as well. Removing this power of $2$ gives
$$
2^{N-\alpha-2}5^N-u=d^2
$$
for some odd integer $d$. Thus $u\equiv-1\pmod8$.

The factor with $j=1$ is $5$ modulo $8$ and all subsequent factors are $1$
modulo $8$. For $t\equiv 1,3,5,7\pmod8$, reducing $3^t$ modulo $32$ gives
$u\equiv 5,7,1,3\pmod8$, respectively. Hence $t\equiv3\pmod8$.

Now $(3^t-1)/2\equiv5\pmod8$, so it has a prime divisor $p\equiv\pm3\pmod8$.
Also $p\ne5$ since $t$ is odd. Reducing the equation for $d^2$ modulo $p$
shows that $2$ is a quadratic residue, since $N$ is even and $N-\alpha-2$
is odd. This contradicts the supplementary law for $2$. $\square$

### Solution 2

Suppose $a\ge 4$. Reducing modulo $16$ gives $3^b\equiv 1$, hence $4\mid b$.
Now $3^b\equiv 1\pmod 5$, so $5\mid x$. It follows that $3^b\equiv 1\pmod{25}$.
Since $3^4\equiv 1+5\pmod{25}$, this implies $5\mid b$.

Finally, $3^5\equiv 1\pmod{11}$ and $a!$ is even. Thus
$$
2^a x^2\equiv 1\pmod{11}.
$$
This is impossible since $a$ is odd and $2$ is a quadratic nonresidue modulo $11$.
$\square$
-/

namespace Bariz.Turkey.TST2024.P4

variable {a b x : ℕ}

lemma odd_exponent (hb : 0 < b)
    (h : 10 ^ a.factorial + 1 = 3 ^ b + 2 ^ a * x ^ 2) : a % 2 = 1 := by
  have e := congrArg (fun z : ℕ => (z : ZMod 3)) h
  push_cast at e
  rw [show (10 : ZMod 3) = 1 by decide, one_pow, show (3 : ZMod 3) = 0 by decide,
      zero_pow hb.ne', zero_add, pow_eq_pow_mod a (show (2 : ZMod 3) ^ 2 = 1 by decide)] at e
  by_contra h₀
  rw [show a % 2 = 0 by omega, pow_zero, one_mul] at e
  exact (show ∀ t : ZMod 3, 1 + 1 ≠ t ^ 2 by decide) x e

lemma exclude_three (hb : 0 < b) (h : 1000001 = 3 ^ b + 8 * x ^ 2) : False := by
  have small : b < 13 := by
    by_contra! big
    have := Nat.pow_le_pow_right (show 0 < 3 by decide) big
    omega
  have e : (1000001 - 3 ^ b) / 8 = x ^ 2 := by omega
  have sq : Nat.sqrt ((1000001 - 3 ^ b) / 8) ^ 2 = (1000001 - 3 ^ b) / 8 := by
    rw [e, sq x, Nat.sqrt_eq, sq]
  interval_cases b <;> norm_num at sq

lemma multiple_of_four (ha : 4 ≤ a)
    (h : 10 ^ a.factorial + 1 = 3 ^ b + 2 ^ a * x ^ 2) : 4 ∣ b := by
  have e := congrArg (fun z : ℕ => (z : ZMod 16)) h
  push_cast at e
  have hz : (10 : ZMod 16) ^ a.factorial = 0 := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (ha.trans (Nat.self_le_factorial a))
    rw [hk, pow_add, show (10 : ZMod 16) ^ 4 = 0 by decide, zero_mul]
  have hw : (2 : ZMod 16) ^ a = 0 := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le ha
    rw [hk, pow_add, show (2 : ZMod 16) ^ 4 = 0 by decide, zero_mul]
  rw [hz, hw, zero_mul, add_zero, zero_add,
      pow_eq_pow_mod b (show (3 : ZMod 16) ^ 4 = 1 by decide)] at e
  exact (show ∀ i : Fin 4, (1 : ZMod 16) = 3 ^ i.val → i.val = 0 by decide)
    (Fin.ofNat 4 b) e |> Nat.dvd_of_mod_eq_zero

/-- Reduction modulo 25 combines the observation that 5 divides x with the next step. -/
lemma multiple_of_five (ha : 4 ≤ a) (hb : 4 ∣ b)
    (h : 10 ^ a.factorial + 1 = 3 ^ b + 2 * x ^ 2) : 5 ∣ b := by
  obtain ⟨k, rfl⟩ := hb
  have e := congrArg (fun z : ℕ => (z : ZMod 25)) h
  push_cast at e
  have hz : (10 : ZMod 25) ^ a.factorial = 0 := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show 2 ≤ a.factorial from
      le_trans (by omega) (Nat.self_le_factorial a))
    rw [hj, pow_add, show (10 : ZMod 25) ^ 2 = 0 by decide, zero_mul]
  rw [hz, zero_add, pow_mul, pow_eq_pow_mod k
    (show ((3 : ZMod 25) ^ 4) ^ 5 = 1 by decide)] at e
  have table : ∀ i : Fin 5, ∀ t : ZMod 25,
      1 = (3 ^ 4) ^ i.val + 2 * t ^ 2 → i.val = 0 := by decide
  exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (table (Fin.ofNat 5 k) x e)) _

lemma impossible (ha : 4 ≤ a) (hb : 0 < b)
    (h : 10 ^ a.factorial + 1 = 3 ^ b + 2 ^ a * x ^ 2) : False := by
  let y := 2 ^ (a / 2) * x
  have h' : 10 ^ a.factorial + 1 = 3 ^ b + 2 * y ^ 2 := by
    have odd := odd_exponent hb h
    rw [h, show 2 ^ a = 2 * (2 ^ (a / 2)) ^ 2 by
      rw [← pow_mul, ← pow_succ', show a / 2 * 2 + 1 = a by omega]]
    rw [mul_assoc, ← mul_pow]
  obtain ⟨s, hs⟩ := multiple_of_five ha (multiple_of_four ha h) h'
  obtain ⟨t, ht⟩ := Nat.dvd_factorial (by decide : 0 < 2) (by omega : 2 ≤ a)
  have e := congrArg (fun z : ℕ => (z : ZMod 11)) h'
  push_cast at e
  rw [hs, ht, pow_mul, pow_mul, show (10 : ZMod 11) ^ 2 = 1 by decide,
      show (3 : ZMod 11) ^ 5 = 1 by decide, one_pow, one_pow] at e
  exact (show ∀ z : ZMod 11, 1 + 1 ≠ 1 + 2 * z ^ 2 by decide) y e

public theorem solution (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (∃ x : ℕ, 10 ^ a.factorial + 1 = 3 ^ b + 2 ^ a * x ^ 2) ↔
      a = 1 ∧ (b = 1 ∨ b = 2) := by
  constructor
  · rintro ⟨x, hx⟩
    have odd := odd_exponent hb hx
    have small : a < 4 := lt_of_not_ge fun h => impossible h hb hx
    rcases show a = 1 ∨ a = 3 by omega with rfl | rfl
    · change 11 = 3 ^ b + 2 * x ^ 2 at hx
      have : b < 3 := by
        by_contra! big
        have := Nat.pow_le_pow_right (show 0 < 3 by decide) big
        omega
      omega
    · exact (exclude_three hb hx).elim
  · rintro ⟨rfl, rfl | rfl⟩
    · exact ⟨2, by decide⟩
    · exact ⟨1, by decide⟩

end Bariz.Turkey.TST2024.P4
