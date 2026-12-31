module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Akdeniz University Mathematical Olympiad 1999, High School 3, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1192235p5819953)

## Restatement

Let $T(n)$ denote the sum of the positive divisors of $n$. Find all integers
$n\ge3$ for which $T(n)^3<n^4$.

## Solution

**Answer.** Every $n\ge3$ except $4,6,12$. The original assertion overlooks
these three cases. Indeed, $T(4)=7$, $T(6)=12$ and $T(12)=28$.

Put $R(n)=T(n)^3/n^4$. This function is multiplicative. For a prime power
$q=p^k$ with $k>0$ we have
$$
\frac{T(q)}q=1+\frac1p+\cdots+\frac1{p^k}<\frac p{p-1}.
$$
Hence for odd $q\ge7$,
$$
R(q)<\frac{27}{8q}<\frac12.
$$
We also have $R(5)<1/2$ and $R(3)=64/81<1$. Thus every odd $m>3$ satisfies
$R(m)<1/2$, since at least one of its prime power factors is greater than $3$.

Write $n=2^k m$ with $m$ odd. We have $R(2^k)<8/2^k$, so $k\ge3$ works.
For $k=0,1,2$ we have $R(2^k)<2$ by direct calculation, so $m>3$ works
as well. This leaves just $3,4,6,12$ in our range. $\square$
-/

namespace Bariz.Turkey.Akdeniz1999.P3_1

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

private lemma prime_power {p : ℕ} (hp : p.Prime) (k : ℕ) :
    σ 1 (p ^ k) * (p - 1) + 1 = p ^ k * p := by
  have e := geom_sum_mul_add (p - 1) (k + 1)
  rw [Nat.sub_add_cancel hp.one_le, pow_succ] at e
  simpa only [sigma_apply_prime_pow hp, mul_one] using e

private lemma odd_power {p k : ℕ} (hp : p.Prime) (odd : Odd (p ^ k)) (big : 7 ≤ p ^ k) :
    2 * σ 1 (p ^ k) ^ 3 < (p ^ k) ^ 4 := by
  have ge : 3 ≤ p := by
    have pos : k ≠ 0 := by rintro rfl; simp at big
    have ne : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr (dvd_pow_self 2 pos))
    have := hp.two_le
    omega
  obtain ⟨r, er⟩ := Nat.exists_eq_add_of_le ge
  rw [add_comm] at er
  subst p
  have e := prime_power hp k
  rw [show r + 3 - 1 = r + 2 by omega] at e
  have h : 2 * σ 1 ((r + 3) ^ k) < 3 * (r + 3) ^ k := by
    apply Nat.lt_of_mul_lt_mul_right (a := r + 2)
    nlinarith [Nat.zero_le ((r + 3) ^ k * r)]
  generalize (r + 3) ^ k = q at h big ⊢
  have cub := Nat.pow_lt_pow_left h (by decide : 3 ≠ 0)
  nlinarith [Nat.mul_le_mul_right (q ^ 3) (show 27 ≤ 4 * q by omega)]

private lemma less_than_one {n : ℕ} (_hn : 1 < n)
    (h : n = 3 ∨ 2 * σ 1 n ^ 3 < n ^ 4) : σ 1 n ^ 3 < n ^ 4 := by
  rcases h with rfl | small
  · decide
  · omega

private lemma odd_part {m : ℕ} (odd : Odd m) (hm : 1 < m) :
    m = 3 ∨ 2 * σ 1 m ^ 3 < m ^ 4 := by
  induction m using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p k hp =>
    by_cases ge : 7 ≤ p ^ k
    · exact .inr (odd_power hp odd ge)
    have : p ^ k = 3 ∨ p ^ k = 5 := by rw [Nat.odd_iff] at odd; omega
    rcases this with h | h <;> rw [h] <;> decide
  | coprime a b ha hb cop ia ib =>
    obtain ⟨oa, ob⟩ := Nat.odd_mul.mp odd
    specialize ia oa ha
    specialize ib ob hb
    have la := less_than_one ha ia
    have lb := less_than_one hb ib
    right
    rw [isMultiplicative_sigma.map_mul_of_coprime cop, mul_pow, mul_pow]
    rcases ia with rfl | sa
    · rcases ib with rfl | sb
      · exact absurd cop (by decide)
      rw [mul_left_comm]
      exact Nat.mul_lt_mul_of_lt_of_lt la sb
    · rw [← mul_assoc]
      exact Nat.mul_lt_mul_of_lt_of_lt sa lb

private lemma dyadic (k : ℕ) : σ 1 (2 ^ k) ^ 3 < 8 * (2 ^ k) ^ 3 := by
  have h := prime_power Nat.prime_two k
  have lt : σ 1 (2 ^ k) < 2 * 2 ^ k := by omega
  simpa only [mul_pow, show (2 : ℕ) ^ 3 = 8 by decide] using
    Nat.pow_lt_pow_left lt (by decide : 3 ≠ 0)

public theorem solution (n : ℕ) (hn : 3 ≤ n) :
    σ 1 n ^ 3 < n ^ 4 ↔ n ≠ 4 ∧ n ≠ 6 ∧ n ≠ 12 := by
  constructor
  · intro lt
    refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> exact absurd lt (by decide)
  rintro ⟨h4, h6, h12⟩
  obtain ⟨k, m, odd, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n ≠ 0)
  have cop := (Nat.coprime_two_left.mpr odd).pow_left k
  by_cases ge : 3 ≤ k
  · have big : 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) ge
    have lt : σ 1 (2 ^ k) ^ 3 < (2 ^ k) ^ 4 := by
      rw [pow_succ' _ 3]
      exact (dyadic k).trans_le (Nat.mul_le_mul_right _ big)
    by_cases h : m = 1
    · rwa [h, mul_one]
    have hm : 1 < m := by rw [Nat.odd_iff] at odd; omega
    rw [isMultiplicative_sigma.map_mul_of_coprime cop, mul_pow, mul_pow]
    exact Nat.mul_lt_mul_of_lt_of_lt lt (less_than_one hm (odd_part odd hm))
  have cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  by_cases h : m ≤ 3
  · have : m = 1 ∨ m = 3 := by rw [Nat.odd_iff] at odd; omega
    rcases cases with rfl | rfl | rfl <;> rcases this with rfl | rfl <;>
      first | decide | norm_num at *
  have sm := (odd_part odd (by omega)).resolve_left (by omega)
  have dk : σ 1 (2 ^ k) ^ 3 < 2 * (2 ^ k) ^ 4 := by
    rcases cases with rfl | rfl | rfl <;> decide
  rw [isMultiplicative_sigma.map_mul_of_coprime cop, mul_pow, mul_pow]
  have := Nat.mul_lt_mul_of_lt_of_lt dk sm
  nlinarith

end Bariz.Turkey.Akdeniz1999.P3_1
