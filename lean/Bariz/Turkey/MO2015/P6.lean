module

public import Mathlib.Data.Nat.GCD.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Carmichael
import Mathlib.Data.Nat.Squarefree

/-!
# Turkey Mathematical Olympiad 2015, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1173784p5650358)

## Restatement

Find all positive integers $n$ such that
$$
2n^2\mid a^n-1
$$
for every positive integer $a$ relatively prime to $n$.

## Solution

**Answer.** $2,6,42,1806$.

If $n$ is odd, taking $a=2$ gives a contradiction. Thus $n$ is even.
Write $\lambda(m)$ for the least common multiple of the orders of the
units modulo $m$. Since $n$ and $2n^2$ have the same prime divisors,
the condition is equivalent to $\lambda(2n^2)\mid n$.
For coprime factors the Chinese remainder theorem gives
$\lambda(uv)=\operatorname{lcm}(\lambda(u),\lambda(v))$.

Suppose $p^e$ is the exact power of the prime $p$ dividing $n$, with $e\ge1$.
For odd $p$, a primitive root modulo $p^{2e}$ gives
$$
p^{2e-1}(p-1)=\lambda(p^{2e})\mid n.
$$
For $p=2$, we similarly get $2^{2e-1}=\lambda(2^{2e+1})\mid n$.
Indeed, for $k\ge3$ every odd number raised to $2^{k-2}$ is $1$ modulo
$2^k$, by repeated squaring starting modulo $8$. This exponent is sharp
since the exact power of $2$ dividing $5^{2^j}-1$ is $2^{j+2}$. Indeed,
the first difference is $5-1=4$, and each squaring adds a factor
$5^{2^j}+1\equiv2\pmod4$.

Thus $2e-1\le e$, so $n$ is squarefree and $p-1\mid n$ for each prime
$p\mid n$. Conversely, these conditions with $2\mid n$ suffice by the same
formulas, since then $p(p-1)\mid n$ for each odd prime $p\mid n$.

Starting with $b=2$, suppose $b\mid n$ and $b<n$. Let $p$ be the smallest
prime divisor of $n/b$. We have $p\nmid b$ and $\gcd(p-1,n/b)=1$, so
$p-1\mid b$. For $b=2,6,42$ this forces $p=3,7,43$, respectively.
For $b=1806$ the even divisors are
$$
2,6,14,42,86,258,602,1806.
$$
Adding one gives either a prime already dividing $b$ or a composite
number. Thus the process stops, and all four values satisfy the conditions.
$\square$
-/

namespace Bariz.Turkey.MO2015.P6

open ArithmeticFunction

private lemma even_of_condition {n : ℕ} (hn : 0 < n)
    (h : ∀ a : ℕ, 0 < a → a.Coprime n → 2 * n ^ 2 ∣ a ^ n - 1) : 2 ∣ n := by
  by_contra odd
  have d := (Nat.dvd_mul_right 2 _).trans
    (h 2 (by decide) (Nat.prime_two.coprime_iff_not_dvd.mpr odd))
  exact Nat.prime_two.not_dvd_one
    ((Nat.dvd_sub_iff_right (Nat.one_le_pow n 2 (by decide))
      (dvd_pow_self 2 hn.ne')).mp d)

private lemma exponent_criterion {n : ℕ} (hn : 0 < n) (he : 2 ∣ n) :
    (∀ a : ℕ, 0 < a → a.Coprime n → 2 * n ^ 2 ∣ a ^ n - 1) ↔
      carmichael (2 * n ^ 2) ∣ n := by
  have hm : 1 < 2 * n ^ 2 := by
    have := Nat.one_le_pow 2 n hn
    omega
  have : NeZero (2 * n ^ 2) := ⟨by omega⟩
  rw [carmichael_eq_exponent' _, Monoid.exponent_dvd_iff_forall_pow_eq_one]
  constructor
  · intro h u
    have co := ZMod.val_coe_unit_coprime u
    have pos : 0 < (u : ZMod (2 * n ^ 2)).val := by
      by_contra! zero
      rw [Nat.eq_zero_of_le_zero zero, Nat.coprime_zero_left] at co
      omega
    have d : n ∣ 2 * n ^ 2 := (dvd_pow_self n (by decide : 2 ≠ 0)).trans (Nat.dvd_mul_left _ _)
    have e := (Nat.modEq_iff_dvd' (Nat.one_le_pow n _ pos)).mpr (h _ pos (co.of_dvd_right d))
    have eq := (ZMod.natCast_eq_natCast_iff _ _ _).mpr e.symm
    rw [Nat.cast_pow, ZMod.natCast_zmod_val, Nat.cast_one] at eq
    exact Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_one]; exact eq)
  · intro h a ha co
    have cop := (co.of_dvd_right he).mul_right (co.pow_right 2)
    have e := congrArg Units.val (h (ZMod.unitOfCoprime a cop))
    rw [Units.val_pow_eq_pow_val, Units.val_one, ZMod.coe_unitOfCoprime] at e
    apply (Nat.modEq_iff_dvd' (Nat.one_le_pow n _ ha)).mp
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [Nat.cast_pow, Nat.cast_one, e]

private lemma prime_factors {n : ℕ} (hn : 0 < n) (h : carmichael (2 * n ^ 2) ∣ n)
    {p : ℕ} (hp : p.Prime) (hd : p ∣ n) : ¬p * p ∣ n ∧ p - 1 ∣ n := by
  let e := n.factorization p
  have ord (k : ℕ) : p ^ k ∣ n ↔ k ≤ e := hp.pow_dvd_iff_le_factorization hn.ne'
  have ep : 1 ≤ e := (ord 1).mp (by simpa using hd)
  have d := pow_dvd_pow_of_dvd ((ord e).mpr le_rfl) 2
  rw [← pow_mul] at d
  have bound : e ≤ 1 ∧ p - 1 ∣ n := by
    by_cases two : p = 2
    · subst p
      have D : 2 ^ (e * 2 + 1) ∣ 2 * n ^ 2 := by
        rw [pow_succ, mul_comm]
        exact Nat.mul_dvd_mul_left _ d
      have lower := (carmichael_dvd D).trans h
      rw [carmichael_two_pow_of_ne_two (by omega)] at lower
      have := (ord _).mp lower
      exact ⟨by omega, one_dvd n⟩
    · have lower := (carmichael_dvd (d.trans (Nat.dvd_mul_left _ 2))).trans h
      rw [carmichael_pow_of_prime_ne_two _ hp two, Nat.totient_prime_pow hp (by omega)] at lower
      have := (ord _).mp ((Nat.dvd_mul_right _ _).trans lower)
      exact ⟨by omega, (Nat.dvd_mul_left _ _).trans lower⟩
  rw [← pow_two, ord]
  omega

private lemma peel_factor {q m d : ℕ} (hq : q.Prime) (h : d ∣ q * m) :
    d ∣ m ∨ ∃ k, d = q * k ∧ k ∣ m := by
  by_cases hd : q ∣ d
  · obtain ⟨k, rfl⟩ := hd
    exact .inr ⟨k, rfl, Nat.dvd_of_mul_dvd_mul_left hq.pos h⟩
  exact .inl ((hq.coprime_iff_not_dvd.mpr hd).symm.dvd_of_dvd_mul_left h)

private lemma odd_candidates {p : ℕ} (hp : p.Prime) (odd : p ≠ 2) (h : p - 1 ∣ 1806) :
    p = 3 ∨ p = 7 ∨ p = 43 := by
  obtain ⟨k, hk⟩ := (hp.even_sub_one odd).two_dvd
  rw [hk] at h
  have dk : k ∣ 43 * (7 * 3) := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) h
  have cases (d : ℕ) (hd : d ∣ 7 * 3) : d = 1 ∨ d = 3 ∨ d = 7 ∨ d = 21 := by
    rcases peel_factor (by decide : Nat.Prime 7) hd with e | ⟨j, rfl, e⟩
    · have := (Nat.dvd_prime Nat.prime_three).mp e
      omega
    · have := (Nat.dvd_prime Nat.prime_three).mp e
      omega
  have exclude (d b : ℕ) (hd : d ∣ b) (hd1 : d ≠ 1) (hdb : d ≠ b) : p ≠ b := by
    rintro rfl
    exact Nat.not_prime_of_dvd_of_ne hd hd1 hdb hp
  have := exclude 3 15 (by decide) (by decide) (by decide)
  have := exclude 3 87 (by decide) (by decide) (by decide)
  have := exclude 7 259 (by decide) (by decide) (by decide)
  have := exclude 3 603 (by decide) (by decide) (by decide)
  have := exclude 13 1807 (by decide) (by decide) (by decide)
  rcases peel_factor (by decide : Nat.Prime 43) dk with e | ⟨j, rfl, e⟩
  · have := cases _ e
    omega
  · have := cases _ e
    omega

private lemma classify {n : ℕ} (he : 2 ∣ n) (sf : Squarefree n)
    (prev : ∀ p : ℕ, p.Prime → p ∣ n → p - 1 ∣ n) :
    n = 2 ∨ n = 6 ∨ n = 42 ∨ n = 1806 := by
  have step (b : ℕ) (hb : b ∣ n) (base : 2 ∣ b) (limit : b ∣ 1806) (ne : n ≠ b) :
      ∃ p, (p = 3 ∨ p = 7 ∨ p = 43) ∧ ¬p ∣ b ∧ p - 1 ∣ b ∧ b * p ∣ n := by
    obtain ⟨r, rfl⟩ := hb
    have hr : r ≠ 1 := fun e ↦ ne (by rw [e, mul_one])
    let p := r.minFac
    have hp : p.Prime := Nat.minFac_prime hr
    have hd : p ∣ r := Nat.minFac_dvd r
    have cop := (Nat.coprime_of_squarefree_mul sf).symm.of_dvd_left hd
    have np := hp.coprime_iff_not_dvd.mp cop
    have odd : p ≠ 2 := fun e ↦ np (e ▸ base)
    have co : (p - 1).Coprime r := by
      apply Nat.coprime_of_dvd
      intro q hq hqp hqr
      have : p ≤ q := Nat.minFac_le_of_dvd hq.two_le hqr
      have := hp.two_le
      have := Nat.le_of_dvd (by omega) hqp
      omega
    have d := co.dvd_of_dvd_mul_right (prev p hp (hd.trans (Nat.dvd_mul_left _ _)))
    exact ⟨p, odd_candidates hp odd (d.trans limit), np, d, Nat.mul_dvd_mul_left _ hd⟩
  by_cases e : n = 2
  · exact .inl e
  right
  have d₆ : 6 ∣ n := by
    obtain ⟨p, rfl | rfl | rfl, _, d, h⟩ := step 2 he (by decide) (by decide) e
    · exact h
    · exact False.elim ((by decide : ¬7 - 1 ∣ 2) d)
    · exact False.elim ((by decide : ¬43 - 1 ∣ 2) d)
  by_cases e : n = 6
  · exact .inl e
  right
  have d₄₂ : 42 ∣ n := by
    obtain ⟨p, rfl | rfl | rfl, np, d, h⟩ := step 6 d₆ (by decide) (by decide) e
    · exact False.elim (np (by decide))
    · exact h
    · exact False.elim ((by decide : ¬43 - 1 ∣ 6) d)
  by_cases e : n = 42
  · exact .inl e
  right
  have d₁₈₀₆ : 1806 ∣ n := by
    obtain ⟨p, rfl | rfl | rfl, np, _, h⟩ := step 42 d₄₂ (by decide) (by decide) e
    · exact False.elim (np (by decide))
    · exact False.elim (np (by decide))
    · exact h
  by_contra e
  obtain ⟨p, rfl | rfl | rfl, np, _, _⟩ := step 1806 d₁₈₀₆ (by decide) (by decide) e
  all_goals exact np (by decide)

private lemma extend {m p : ℕ} (hp : p.Prime) (odd : p ≠ 2) (co : m.Coprime (p ^ 2))
    (base : carmichael m ∣ p * (p - 1)) : carmichael (m * p ^ 2) ∣ p * (p - 1) := by
  rw [carmichael_mul co, carmichael_pow_of_prime_ne_two _ hp odd,
    Nat.totient_prime_pow hp (by decide)]
  exact Nat.lcm_dvd base (by simp)

public theorem solution (n : ℕ) (hn : 0 < n) :
    (∀ a : ℕ, 0 < a → a.Coprime n → 2 * n ^ 2 ∣ a ^ n - 1) ↔
      n = 2 ∨ n = 6 ∨ n = 42 ∨ n = 1806 := by
  constructor
  · intro h
    have he := even_of_condition hn h
    have facts := @prime_factors n hn ((exponent_criterion hn he).mp h)
    have sf := Nat.squarefree_iff_prime_squarefree.mpr
      (fun p hp d ↦ (facts hp ((Nat.dvd_mul_right p p).trans d)).1 d)
    exact classify he sf (fun _ hp hd ↦ (facts hp hd).2)
  · intro cases
    have he : 2 ∣ n := by rcases cases with rfl | rfl | rfl | rfl <;> decide
    apply (exponent_criterion hn he).mpr
    have two : carmichael (2 ^ 3) ∣ 2 := by
      rw [carmichael_two_pow_of_ne_two (by decide)]
      decide
    have six : carmichael 72 ∣ 6 :=
      extend (m := 8) Nat.prime_three (by decide) (by decide) (two.trans (by decide))
    have next : carmichael 3528 ∣ 42 :=
      extend (m := 72) (by decide : Nat.Prime 7) (by decide) (by decide)
        (six.trans (by decide))
    have last : carmichael 6523272 ∣ 1806 :=
      extend (m := 3528) (by decide : Nat.Prime 43) (by decide) (by decide)
        (next.trans (by decide))
    rcases cases with rfl | rfl | rfl | rfl
    · exact two
    · exact six
    · exact next
    · exact last

end Bariz.Turkey.MO2015.P6
