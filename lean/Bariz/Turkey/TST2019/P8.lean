module

public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Tactic.Linarith

/-!
# Turkey Team Selection Test 2019, Problem 8

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1810143p12054546)

## Restatement

Let $p>2$ be a prime and $m,n$ be positive integers with $m>1$. Suppose
that $\frac{m^{pn}-1}{m^n-1}$ is prime. Prove that $pn\mid (p-1)^n+1$.

## Solution

Write $q=(m^{pn}-1)/(m^n-1)$. Suppose $n>1$. Then
$$
(m^p-1)(m^n-1)<m^{p+n}-1\le m^{pn}-1,
$$
so $q>m^p-1$. Since $q$ is prime and $m^p-1\mid q(m^n-1)$, it follows
that $m^p-1\mid m^n-1$. Thus $p\mid n$, as is seen by reducing $m^n-1$
modulo $m^p-1$.

Write $n=pt$. Replacing $(m,n)$ by $(m^p,t)$ leaves $q$ unchanged. Thus
by induction on $n$ we have $pt\mid (p-1)^t+1$, the case $n=1$ being
clear. Put $x=(p-1)^t$. Then
$$
x^p+1=(x+1)(x^{p-1}-x^{p-2}+\cdots-x+1).
$$
The second factor is divisible by $p$, since $x\equiv-1\pmod p$ and it
has $p$ terms, each congruent to $1$. Hence $pn\mid x^p+1$. $\square$
-/

namespace Bariz.Turkey.TST2019.P8

variable {p m n : ℕ}

/-- When n > 1 the prime quotient is too large to divide m^p − 1. -/
private lemma step (hp : 2 < p) (hm : 1 < m) (hn : 1 < n)
    (prime : ((m ^ (p * n) - 1) / (m ^ n - 1)).Prime) : p ∣ n := by
  let q := (m ^ (p * n) - 1) / (m ^ n - 1)
  have eq : q * (m ^ n - 1) = m ^ (p * n) - 1 :=
    Nat.div_mul_cancel ((Nat.pow_sub_one_dvd_pow_sub_one_iff hm).mpr (dvd_mul_left n p))
  have big : m ^ p - 1 < q := by
    have mp := Nat.one_lt_pow (show p ≠ 0 by omega) hm
    have mn := Nat.one_lt_pow (show n ≠ 0 by omega) hm
    have ex : p + n ≤ p * n := by nlinarith
    have bound := Nat.pow_le_pow_right (show 0 < m by omega) ex
    have total := Nat.one_lt_pow (show p * n ≠ 0 by positivity) hm
    by_contra! small
    have le := Nat.mul_le_mul_right (m ^ n - 1) small
    rw [eq, Nat.mul_sub, Nat.sub_mul, Nat.one_mul, Nat.mul_one, ← pow_add] at le
    omega
  have cop : (m ^ p - 1).Coprime q :=
    (prime.coprime_iff_not_dvd.mpr fun h =>
      (not_le_of_gt big) (Nat.le_of_dvd (Nat.sub_pos_of_lt
        (Nat.one_lt_pow (show p ≠ 0 by omega) hm)) h)).symm
  apply (Nat.pow_sub_one_dvd_pow_sub_one_iff hm).mp
  apply cop.dvd_of_dvd_mul_left
  rw [eq]
  exact (Nat.pow_sub_one_dvd_pow_sub_one_iff hm).mpr (dvd_mul_right p n)

/-- If x is −1 modulo p, the second factor of x^p + 1 supplies one more p. -/
private lemma lift (odd : Odd p) {x t : ℕ} (h : p * t ∣ x + 1) :
    p * (p * t) ∣ x ^ p + 1 := by
  have d : (p : ℤ) * (t : ℤ) ∣ (x : ℤ) - (-1) := by
    rw [sub_neg_eq_add]
    exact_mod_cast h
  have eq : (p : ℤ) * (p * (t : ℤ)) ∣ (x : ℤ) ^ p - (-1) ^ p := by
    rw [← geom_sum₂_mul]
    refine mul_dvd_mul ?_ d
    exact (dvd_geom_sum₂_iff_of_dvd_sub' ((dvd_mul_right (p : ℤ) (t : ℤ)).trans d)).mpr
      (dvd_mul_right _ _)
  rw [odd.neg_one_pow, sub_neg_eq_add] at eq
  exact_mod_cast eq

public theorem solution (prime : p.Prime) (hp : 2 < p) (hm : 1 < m) (hn : 0 < n)
    (q : ((m ^ (p * n) - 1) / (m ^ n - 1)).Prime) : p * n ∣ (p - 1) ^ n + 1 := by
  induction n using Nat.strong_induction_on generalizing m with
  | ind n ih =>
    by_cases e : n = 1
    · rw [e, mul_one, pow_one, Nat.sub_add_cancel (by omega)]
    obtain ⟨t, rfl⟩ := step hp hm (by omega) q
    have ht : 0 < t := Nat.pos_of_mul_pos_left hn
    have smaller : t < p * t := by nlinarith
    have hq : (((m ^ p) ^ (p * t) - 1) / ((m ^ p) ^ t - 1)).Prime := by
      rwa [← pow_mul, ← pow_mul]
    have d := ih t smaller (Nat.one_lt_pow prime.ne_zero hm) ht hq
    rw [mul_comm p t, pow_mul, mul_comm t p]
    exact lift (prime.odd_of_ne_two (by omega)) d

end Bariz.Turkey.TST2019.P8
