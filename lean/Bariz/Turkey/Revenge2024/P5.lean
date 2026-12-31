module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Data.Nat.Totient
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Associated
import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey Olympic Revenge 2024, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3373549p31408099)

## Restatement

Let $\sigma(n)$ be the sum of the positive divisors of $n$ and $\varphi(n)$
the number of integers $1\le m\le n$ coprime to $n$. Let $a$ be a positive
real number.

a) Prove that some positive integer $n$ satisfies
$\frac{\sigma(\varphi(n))}{\varphi(\sigma(n))}>a$.

b) Prove that some positive integer $n$ satisfies
$\frac{\sigma(\varphi(n))}{\varphi(\sigma(n))}<a$.

Proposed by Deniz Can Karaçelebi

## Solution

Write $H_k=1+\frac12+\dots+\frac1k$. If $1,2,\dots,k$ all divide $m$, then
$$
\sigma(m)=\sum_{d\mid m}\frac{m}{d}\ge mH_k.
$$

**a)** Take $k$ so large that $H_k>3a$ and choose a prime $p\equiv 1\pmod{k!}$.
Then $\sigma(\varphi(p))=\sigma(p-1)\ge (p-1)H_k$, while
$\varphi(\sigma(p))\le p+1\le3(p-1)$. Thus $n=p$ works.

**b)** Now choose $k\ge2$ with $H_k>2/a$. Let $P$ be the product of all primes up
to $k$, take a prime $q>P^4$ and put $n=P^{q-1}$. Again every integer from $1$
to $k$ divides $n$, so $T=\sigma(n)\ge nH_k$.

First, every prime factor of $m=\varphi(n)$ divides some $p$ or $p-1$ with
$p\le k$ prime, so it divides $n$. Thus
$$
\frac{\sigma(m)}{m}
=\prod_{p\mid n}\left(1+\frac1p+\dots+\frac{1}{p^{v_p(m)}}\right)
\le\prod_{p\mid n}\frac{p}{p-1}
=\frac{n}{m}.
$$
This gives $\sigma(\varphi(n))\le n$.

Next, any prime $r\mid T$ divides some $1+p+\cdots+p^{q-1}$. Hence
$p^q\equiv1\pmod r$. If $p\equiv1\pmod r$ then $r\mid q$, so $r=q$.
Otherwise $p$ has order $q$ modulo $r$, so $q\mid r-1$. In either case $r\ge q$.

If $T$ has $t$ distinct prime factors, then
$$
P^{4t}\le q^t\le T\le n^2=P^{2(q-1)},
$$
so $2t\le q$. Among $1,\dots,T$ there are at most $tT/q$ integers divisible
by at least one of these primes. Consequently $\varphi(T)\ge T/2$ and
$$
\frac{\sigma(\varphi(n))}{\varphi(\sigma(n))}
\le \frac{2n}{T}\le \frac{2}{H_k}<a.
$$
$\square$
-/

namespace Bariz.Turkey.Revenge2024.P5

open Nat ArithmeticFunction Finset Filter
open scoped ArithmeticFunction.sigma

variable {n k m p q r : ℕ}

noncomputable def harmonicSum (k : ℕ) : ℝ := ∑ i ∈ range k, 1 / (↑i + 1)

lemma large_harmonic (a : ℝ) : ∃ k, 2 ≤ k ∧ a < harmonicSum k :=
  ((eventually_ge_atTop (2 : ℕ)).and
    (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually (eventually_gt_atTop a))).exists

lemma sigma_lower (hm : 0 < m) (h : ∀ d, 0 < d → d ≤ k → d ∣ m) :
    (m : ℝ) * harmonicSum k ≤ σ 1 m := by
  have sub : (range k).image Nat.succ ⊆ m.divisors := by
    intro d hd
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hd
    exact mem_divisors.mpr ⟨h _ (succ_pos i) (mem_range.mp hi), hm.ne'⟩
  rw [sigma_eq_sum_div, harmonicSum, mul_sum]
  push_cast
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (by intros; positivity))
  rw [sum_image Nat.succ_injective.injOn]
  apply sum_le_sum
  intro i hi
  rw [Nat.cast_div (h _ (succ_pos i) (mem_range.mp hi)) (by positivity)]
  simp [div_eq_mul_inv]

@[expose] public noncomputable def ratio (n : ℕ) : ℝ := (σ 1 (φ n) : ℝ) / φ (σ 1 n)

lemma large_ratio (a : ℝ) (ha : 0 < a) : ∃ n, 0 < n ∧ a < ratio n := by
  obtain ⟨k, _, hk⟩ := large_harmonic (3 * a)
  obtain ⟨p, hp, hgt, hmod⟩ := exists_prime_gt_modEq_one 2 (factorial_ne_zero k)
  have h : 0 < p - 1 := by omega
  have eq : σ 1 p = p + 1 := by
    simpa [sum_range_succ, add_comm] using sigma_one_apply_prime_pow (i := 1) hp
  have bound : (φ (σ 1 p) : ℝ) ≤ 3 * ↑(p - 1) := by
    rw [eq]
    exact_mod_cast (show φ (p + 1) ≤ 3 * (p - 1) by have := totient_le (p + 1); omega)
  have pos : 0 < (φ (σ 1 p) : ℝ) := by
    exact_mod_cast totient_pos.mpr (sigma_pos_iff.mpr hp.pos)
  refine ⟨p, hp.pos, (lt_div_iff₀ pos).mpr ?_⟩
  rw [totient_prime hp]
  calc
    _ ≤ a * (3 * ↑(p - 1)) := mul_le_mul_of_nonneg_left bound ha.le
    _ = (↑(p - 1) : ℝ) * (3 * a) := by ring
    _ < ↑(p - 1) * harmonicSum k := by gcongr
    _ ≤ _ := sigma_lower h fun _ hd hd' => (dvd_factorial hd hd').trans hmod.symm.dvd'

/-- A prime dividing a geometric sum of prime length is at least its length. -/
lemma large_prime_factor (hq : q.Prime) (hr : r.Prime)
    (h : r ∣ ∑ i ∈ range q, p ^ i) : q ≤ r := by
  let : Fact r.Prime := ⟨hr⟩
  have hs : (∑ i ∈ range q, (p : ZMod r) ^ i) = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ r).mpr h
  have hp : (p : ZMod r) ^ q = 1 := by
    rw [← sub_eq_zero, ← geom_sum_mul, hs, zero_mul]
  rcases (dvd_prime hq).mp (orderOf_dvd_of_pow_eq_one hp) with h1 | hq'
  · rw [orderOf_eq_one_iff.mp h1] at hs
    have hd : r ∣ q := (ZMod.natCast_eq_zero_iff _ r).mp (by simpa using hs)
    exact le_of_eq ((dvd_prime hq).mp hd |>.resolve_left hr.ne_one).symm
  · have hp' : (p : ZMod r) ≠ 0 := by
      intro he
      simp [he, zero_pow hq.ne_zero] at hp
    have hd := ZMod.orderOf_dvd_card_sub_one hp'
    rw [hq'] at hd
    exact (le_of_dvd (Nat.sub_pos_of_lt hr.one_lt) hd).trans (sub_le _ _)


/-- Euler's product for the totient introduces no primes larger than k. -/
lemma totient_subset (hn : 0 < n) (h : n.primeFactors = primesLE k) :
    (φ n).primeFactors ⊆ n.primeFactors := by
  intro r hr
  obtain ⟨hr, hd, _⟩ := mem_primeFactors.mp hr
  have dvd : r ∣ n * ∏ p ∈ n.primeFactors, (p - 1) := by
    rw [← totient_mul_prod_primeFactors]
    exact dvd_mul_of_dvd_left hd _
  rcases hr.dvd_mul.mp dvd with h₁ | h₂
  · exact mem_primeFactors.mpr ⟨hr, h₁, hn.ne'⟩
  obtain ⟨p, hp, hpr⟩ := (hr.prime.dvd_finsetProd_iff _).mp h₂
  rw [h] at hp ⊢
  obtain ⟨hle, hp⟩ := mem_primesLE.mp hp
  have hrp := le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hpr
  exact mem_primesLE.mpr ⟨by omega, hr⟩

/-- Extend the product for σ(m) to all primes dividing n, with zero exponents
at the primes absent from m. -/
lemma sigma_upper (hm : 0 < m) (h : m.primeFactors ⊆ n.primeFactors) :
    σ 1 m * (∏ p ∈ n.primeFactors, (p - 1)) ≤ m * ∏ p ∈ n.primeFactors, p := by
  have hz (p : ℕ) (hp : p ∉ m.primeFactors) : m.factorization p = 0 :=
    not_ne_iff.mp (fun he => hp (Finsupp.mem_support_iff.mpr he))
  have prodm : m = ∏ p ∈ n.primeFactors, p ^ m.factorization p :=
    (prod_primeFactors_pow_factorization hm.ne').trans
      (prod_subset h fun p _ hp => by simp [hz p hp])
  have prods : σ 1 m =
      ∏ p ∈ n.primeFactors, ∑ i ∈ range (m.factorization p + 1), p ^ i := by
    rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hm.ne']
    simp only [mul_one]
    exact prod_subset h fun p _ hp => by simp [hz p hp]
  rw [prods]
  conv_rhs => lhs; rw [prodm]
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  apply Finset.prod_le_prod
  intro p hp
  have hgeo := geom_sum_mul_add (p - 1) (m.factorization p + 1)
  rw [Nat.sub_add_cancel (prime_of_mem_primeFactors hp).one_le, pow_succ] at hgeo
  exact le_of_succ_le hgeo.le

lemma numerator_bound (hn : 0 < n) (h : n.primeFactors = primesLE k) :
    σ 1 (φ n) ≤ n := by
  have pos : 0 < ∏ p ∈ n.primeFactors, (p - 1) :=
    prod_pos fun _ hp => Nat.sub_pos_of_lt (prime_of_mem_primeFactors hp).one_lt
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [← totient_mul_prod_primeFactors]
  exact sigma_upper (totient_pos.mpr hn) (totient_subset hn h)

/-- A union bound over the multiples of the distinct prime divisors of T. -/
lemma half_totient {T : ℕ} (hT : 0 < T) (hq : 0 < q)
    (hl : ∀ r ∈ T.primeFactors, q ≤ r) (hc : 2 * #T.primeFactors ≤ q) :
    T ≤ 2 * φ T := by
  let bad := {i ∈ range T | ¬ T.Coprime i}
  let mult (r : ℕ) := (range (T / r)).image (r * ·)
  have sub : bad ⊆ T.primeFactors.biUnion mult := by
    intro i hi
    obtain ⟨hit, hn⟩ := mem_filter.mp hi
    by_contra h
    apply hn
    refine coprime_of_dvd fun r hr hrt hri => h (mem_biUnion.mpr
      ⟨r, mem_primeFactors.mpr ⟨hr, hrt, hT.ne'⟩,
        mem_image.mpr ⟨i / r, ?_, Nat.mul_div_cancel' hri⟩⟩)
    rw [mem_range, ← Nat.mul_lt_mul_left hr.pos, Nat.mul_div_cancel' hri, Nat.mul_div_cancel' hrt]
    exact mem_range.mp hit
  have count : q * #bad ≤ #T.primeFactors * T := by
    calc
      _ ≤ q * ∑ r ∈ T.primeFactors, #(mult r) :=
        Nat.mul_le_mul_left q ((card_le_card sub).trans card_biUnion_le)
      _ ≤ ∑ _r ∈ T.primeFactors, T := by
        rw [mul_sum]
        apply sum_le_sum
        intro r hr
        have bound : #(mult r) ≤ T / r := card_image_le.trans (card_range _).le
        exact (Nat.mul_le_mul (hl _ hr) bound).trans (Nat.mul_div_le T r)
      _ = _ := by simp
  have half : 2 * #bad ≤ T := by
    apply Nat.le_of_mul_le_mul_left _ hq
    calc
      _ = 2 * (q * #bad) := by ring
      _ ≤ 2 * (#T.primeFactors * T) := Nat.mul_le_mul_left _ count
      _ ≤ q * T := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hc
  have total : φ T + #bad = T := by
    rw [totient_eq_card_coprime, card_filter_add_card_filter_not, card_range]
  omega


lemma small_ratio (a : ℝ) (ha : 0 < a) : ∃ n, 0 < n ∧ ratio n < a := by
  obtain ⟨k, hk, hH⟩ := large_harmonic (2 / a)
  let P := primorial k
  have hp : 1 < P := hk.trans le_primorial_self
  obtain ⟨q, hq, hq'⟩ := exists_infinite_primes (P ^ 4 + k + 1)
  let n := P ^ (q - 1)
  have hn : 0 < n := pow_pos (by omega : 0 < P) _
  have primes : n.primeFactors = primesLE k := by
    rw [show n = P ^ (q - 1) from rfl, primeFactors_pow _ (by omega)]
    exact primeFactors_primorial k
  have expo (p : ℕ) (h : p ∈ primesLE k) : n.factorization p = q - 1 := by
    have hmem : p ∈ P.primeFactors := by rwa [primeFactors_primorial]
    have nonzero : P.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hmem
    have bound : P.factorization p ≤ 1 := (squarefree_primorial k).natFactorization_le_one p
    simp [n, factorization_pow, show P.factorization p = 1 by omega]
  have small (d : ℕ) (hd : 0 < d) (hle : d ≤ k) : d ∣ n := by
    refine (factorization_le_iff_dvd hd.ne' hn.ne').mp ?_
    intro p
    by_cases hz : d.factorization p = 0
    · simp [hz]
    obtain ⟨hpp, hdvd, _⟩ := mem_primeFactors.mp
      (show p ∈ d.primeFactors from Finsupp.mem_support_iff.mpr hz)
    rw [expo p (mem_primesLE.mpr ⟨(le_of_dvd hd hdvd).trans hle, hpp⟩)]
    have := factorization_lt p hd.ne'
    omega
  let T := σ 1 n
  have hT : 0 < T := sigma_pos_iff.mpr hn
  have large (r : ℕ) (hr : r ∈ T.primeFactors) : q ≤ r := by
    obtain ⟨hr, hd, _⟩ := mem_primeFactors.mp hr
    unfold T at hd
    rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn.ne', primes] at hd
    obtain ⟨p, hmem, hdiv⟩ := (hr.prime.dvd_finsetProd_iff _).mp hd
    apply large_prime_factor (p := p) hq' hr
    simpa [expo p hmem, Nat.sub_add_cancel hq'.one_le] using hdiv
  have few : 2 * #T.primeFactors ≤ q := by
    have power : P ^ (4 * #T.primeFactors) ≤ P ^ ((q - 1) * 2) := by
      rw [pow_mul, pow_mul]
      calc
        _ ≤ ∏ r ∈ T.primeFactors, r := by
          rw [← prod_const]
          exact Finset.prod_le_prod fun r hr => le_trans (by omega) (large r hr)
        _ ≤ T := le_of_dvd hT (prod_primeFactors_dvd T)
        _ ≤ _ := sigma_le_pow_succ 1 n
    have := (Nat.pow_le_pow_iff_right hp).mp power
    omega
  have lower : (n : ℝ) * harmonicSum k ≤ T := sigma_lower hn small
  have half : (T : ℝ) ≤ 2 * ↑(φ T) := by
    exact_mod_cast half_totient hT hq'.pos large few
  have upper : (σ 1 (φ n) : ℝ) ≤ n := by exact_mod_cast numerator_bound hn primes
  have pos : 0 < (φ T : ℝ) := by exact_mod_cast totient_pos.mpr hT
  refine ⟨n, hn, (div_lt_iff₀ pos).mpr (upper.trans_lt ?_)⟩
  have step : 2 / a * ↑n < 2 * ↑(φ T) := by
    rw [mul_comm]
    exact (mul_lt_mul_of_pos_left hH (by positivity)).trans_le (lower.trans half)
  rw [div_mul_eq_mul_div, div_lt_iff₀ ha] at step
  linarith

public theorem solution (a : ℝ) (ha : 0 < a) :
    (∃ n, 0 < n ∧ a < ratio n) ∧ (∃ n, 0 < n ∧ ratio n < a) :=
  ⟨large_ratio a ha, small_ratio a ha⟩

end Bariz.Turkey.Revenge2024.P5
