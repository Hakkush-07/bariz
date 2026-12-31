module

public import Mathlib.NumberTheory.Divisors
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-!
# Turkey Mathematical Olympiad 2018, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1747650p11382313)

## Restatement

Let $a_0=0$ and let $a_1,a_2,\ldots$ be nonnegative integers satisfying
$$
\sum_{i=1}^n a_{\lfloor n/i\rfloor}=n^{10}
$$
for every positive integer $n$. Prove that
$$
\frac{c^{a_n}-c^{a_{n-1}}}{n}
$$
is an integer for all positive integers $c,n$.

## Solution

We prove the result with $10$ replaced by any integer $k\ge2$.
First, $a_n\le n^k$. Thus
$$
n^k-a_n\le\sum_{i=2}^n\left(\frac ni\right)^k
\le n^k\sum_{i=2}^n\left(\frac1{i-1}-\frac1i\right)
=n^k-n^{k-1}.
$$
In particular $a_n\ge n^{k-1}\ge n$.

Write $b_n=a_n-a_{n-1}$ and $F(n)=n^k-(n-1)^k$. Subtracting the equations
for $n$ and $n-1$, we get
$$
F(n)=\sum_{i\mid n}b_{n/i}=\sum_{d\mid n}b_d,
$$
since $\lfloor n/i\rfloor$ increases by one precisely when $i\mid n$.

Fix a prime power $p^e$ with $e\ge1$. We claim that whenever $p^e\mid n$,
$$
\varphi(p^e)=p^{e-1}(p-1)\mid b_n.
$$
Indeed, $n-n/p$ is divisible by $\varphi(p^e)$, so the same holds for
$$
F(n)-F(n/p)=\sum_{\substack{d\mid n\\d\nmid n/p}} b_d.
$$
Every $d$ in this sum is divisible by $p^e$, since $p\nmid n/d$.
Thus by induction on $n$ all terms except possibly $b_n$ are divisible by
$\varphi(p^e)$, proving the claim.

Now $c^{a_n}\equiv c^{a_{n-1}}\pmod{p^e}$ by Euler's theorem if $p\nmid c$.
If $p\mid c$, both sides are zero modulo $p^e$ since
$a_n,a_{n-1}\ge n-1\ge p^e-1\ge e$. This proves the result. $\square$
-/

namespace Bariz.Turkey.MO2018.P3

open Finset

variable {a : ℕ → ℕ} {k n p e : ℕ}

@[expose] public def Rule (k : ℕ) (a : ℕ → ℕ) : Prop :=
  a 0 = 0 ∧ ∀ n : ℕ, 0 < n → ∑ i ∈ Ioc 0 n, a (n / i) = n ^ k

/-- The telescoping estimate, with denominators cleared. -/
private lemma tail (hk : 2 ≤ k) (hn : 0 < n) :
    (∑ i ∈ Ioc 1 n, (n / i) ^ k) + n ^ (k - 1) ≤ n ^ k := by
  have bound (j : ℕ) (hj : j ≤ n) :
      j * ((∑ i ∈ Ioc j n, (n / i) ^ k) + n ^ (k - 1)) ≤ n ^ k := by
    induction hj using Nat.decreasingInduction with
    | self =>
      rw [Ioc_self, sum_empty, zero_add, ← pow_succ', Nat.sub_add_cancel (by omega)]
    | of_succ j hj ih =>
      rw [← sum_Ioc_consecutive _ (Nat.le_succ j) hj, Nat.Ioc_succ_singleton, sum_singleton]
      have term : j * (j + 1) * (n / (j + 1)) ^ k ≤ n ^ k := by
        calc
          _ ≤ (j + 1) ^ k * (n / (j + 1)) ^ k := by
            apply Nat.mul_le_mul_right
            apply le_trans _ (Nat.pow_le_pow_right (Nat.succ_pos j) hk)
            rw [sq]
            exact Nat.mul_le_mul_right _ (Nat.le_succ j)
          _ ≤ n ^ k := by
            rw [← mul_pow]
            exact Nat.pow_le_pow_left (Nat.mul_div_le _ _) _
      apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos j)
      simp only [Nat.succ_eq_add_one]
      linear_combination term + j * ih
  simpa using bound 1 hn

private lemma lower (hk : 2 ≤ k) (h : Rule k a) (hn : 0 < n) : n ≤ a n := by
  have split (m : ℕ) (hm : 0 < m) :
      a m + ∑ i ∈ Ioc 1 m, a (m / i) = m ^ k := by
    have eq := h.2 m hm
    rw [← sum_Ioc_consecutive _ (show 0 ≤ 1 by decide) hm, Nat.Ioc_succ_singleton,
      sum_singleton, Nat.div_one] at eq
    exact eq
  have upper : ∑ i ∈ Ioc 1 n, a (n / i) ≤ ∑ i ∈ Ioc 1 n, (n / i) ^ k := by
    apply sum_le_sum
    intro i hi
    obtain ⟨lo, hi⟩ := mem_Ioc.mp hi
    have := split (n / i) (Nat.div_pos hi (by omega))
    omega
  have := tail hk hn
  have := split n hn
  have := Nat.le_self_pow (by omega : k - 1 ≠ 0) n
  omega

private def delta (a : ℕ → ℕ) (n : ℕ) : ℤ := (a n : ℤ) - a (n - 1)

/-- Subtract consecutive equations. Only the indices dividing n contribute. -/
private lemma difference (h : Rule k a) (hk : 2 ≤ k) (hn : 0 < n) :
    ∑ d ∈ n.divisors, delta a d = (n : ℤ) ^ k - ((n - 1 : ℕ) : ℤ) ^ k := by
  have all (m : ℕ) : ∑ i ∈ Ioc 0 m, (a (m / i) : ℤ) = (m : ℤ) ^ k := by
    by_cases hm : m = 0
    · simp [hm, zero_pow (by omega : k ≠ 0)]
    · exact_mod_cast h.2 m (by omega)
  have prev : ∑ i ∈ Ioc 0 n, (a ((n - 1) / i) : ℤ) = ((n - 1 : ℕ) : ℤ) ^ k := by
    have eq := sum_Ioc_succ_top (Nat.zero_le (n - 1)) (fun i => (a ((n - 1) / i) : ℤ))
    rw [Nat.sub_add_cancel hn, all, Nat.div_eq_of_lt (by omega : n - 1 < n), h.1] at eq
    simpa using eq
  have divs : n.divisors = (Ioc 0 n).filter (fun i => i ∣ n) := by
    ext i
    rw [mem_filter, mem_Ioc]
    exact ⟨fun hi => ⟨⟨Nat.pos_of_mem_divisors hi, Nat.divisor_le hi⟩,
      Nat.dvd_of_mem_divisors hi⟩, fun hi => Nat.mem_divisors.mpr ⟨hi.2, hn.ne'⟩⟩
  rw [← Nat.sum_div_divisors n, divs, sum_filter, ← all n, ← prev, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  have next := Nat.succ_div (a := n - 1) (b := i)
  rw [Nat.sub_add_cancel hn] at next
  by_cases di : i ∣ n <;> simp [di, delta, next]

/-- The difference of the exponents is a multiple of φ(p^(e+1))
whenever the prime power divides the index. -/
private lemma period (h : Rule k a) (hk : 2 ≤ k) (hp : p.Prime) (hn : 0 < n)
    (pe : p ^ (e + 1) ∣ n) : (Nat.totient (p ^ (e + 1)) : ℤ) ∣ delta a n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have pn : p ∣ n := (dvd_pow_self p (Nat.succ_ne_zero e)).trans pe
    have pos := Nat.div_pos (Nat.le_of_dvd hn pn) hp.pos
    let q := Nat.totient (p ^ (e + 1))
    have same : n / p ≡ n [MOD q] := by
      apply (Nat.modEq_iff_dvd' (Nat.div_le_self n p)).mpr
      have d : p ^ e ∣ n / p := (Nat.dvd_div_iff_mul_dvd pn).mpr (by rwa [← pow_succ'])
      have eq : n - n / p = n / p * (p - 1) := by
        rw [Nat.mul_sub, Nat.div_mul_cancel pn, mul_one]
      rw [eq]
      unfold q
      rw [Nat.totient_prime_pow_succ hp]
      exact Nat.mul_dvd_mul_right d _
    let S := n.divisors \ (n / p).divisors
    have all : (q : ℤ) ∣ ∑ d ∈ S, delta a d := by
      unfold S
      rw [sum_sdiff_eq_sub (Nat.divisors_subset_of_dvd hn.ne' (Nat.div_dvd_of_dvd pn)),
        difference h hk hn, difference h hk pos]
      have prev : n / p - 1 ≡ n - 1 [MOD q] :=
        Nat.ModEq.sub pos hn same (Nat.ModEq.refl 1)
      have dx := Nat.modEq_iff_dvd.mp (same.pow k)
      have dy := Nat.modEq_iff_dvd.mp (prev.pow k)
      rw [Nat.cast_pow, Nat.cast_pow] at dx
      rw [Nat.cast_pow, Nat.cast_pow] at dy
      convert dvd_sub dx dy using 1
      ring
    have mem : n ∈ S := by
      refine mem_sdiff.mpr ⟨Nat.mem_divisors_self _ hn.ne', fun d => ?_⟩
      exact (Nat.div_lt_self hn hp.one_lt).not_ge (Nat.divisor_le d)
    have rest : (q : ℤ) ∣ ∑ d ∈ S.erase n, delta a d := by
      apply dvd_sum
      intro d hd
      obtain ⟨ne, ds⟩ := mem_erase.mp hd
      obtain ⟨dn, out⟩ := mem_sdiff.mp ds
      apply ih d (lt_of_le_of_ne (Nat.divisor_le dn) ne) (Nat.pos_of_mem_divisors dn)
      have prod := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors dn)
      have co : p.Coprime (n / d) := by
        apply hp.coprime_iff_not_dvd.mpr
        intro pd
        apply out
        refine Nat.mem_divisors.mpr ⟨(Nat.dvd_div_iff_mul_dvd pn).mpr ?_, pos.ne'⟩
        exact prod ▸ Nat.mul_dvd_mul_right pd d
      exact (co.pow_left (e + 1)).dvd_of_dvd_mul_left (by rwa [prod])
    rw [← sum_erase_add _ _ mem] at all
    exact (dvd_add_right rest).mp all

/-- Reduce exponents by Euler's theorem when the base is a unit. -/
private lemma power {c q i j : ℕ} (co : c.Coprime q) (eq : i ≡ j [MOD q.totient]) :
    c ^ i ≡ c ^ j [MOD q] := by
  have reduce (t : ℕ) : c ^ t ≡ c ^ (t % q.totient) [MOD q] := by
    have e := (Nat.ModEq.pow_totient co).pow (t / q.totient)
    rw [← pow_mul, one_pow] at e
    have hh := e.mul_left (c ^ (t % q.totient))
    rwa [← pow_add, Nat.mod_add_div, mul_one] at hh
  exact (reduce i).trans ((congrArg (fun r => c ^ r % q) eq).trans (reduce j).symm)

private lemma localCongruence (h : Rule k a) (hk : 2 ≤ k) (hn : 0 < n)
    (c : ℕ) (hp : p.Prime) (pe : p ^ (e + 1) ∣ n) :
    c ^ a n ≡ c ^ a (n - 1) [MOD p ^ (e + 1)] := by
  rcases Nat.coprime_or_dvd_of_prime hp c with co | d
  · apply power (co.symm.pow_right _)
    exact (Nat.modEq_iff_dvd.mpr (period h hk hp hn pe)).symm
  · have bound := Nat.le_of_dvd hn pe
    have lt := Nat.lt_pow_self (n := e + 1) hp.one_lt
    have zero (i : ℕ) (hi : n - 1 ≤ i) : c ^ a i ≡ 0 [MOD p ^ (e + 1)] := by
      have := lower hk h (by omega : 0 < i)
      exact Nat.modEq_zero_iff_dvd.mpr ((pow_dvd_pow_of_dvd d _).trans
        (Nat.pow_dvd_pow c (by omega)))
    exact (zero n (by omega)).trans (zero _ le_rfl).symm

public theorem congruence (hk : 2 ≤ k) (h : Rule k a) (c n : ℕ) (hn : 0 < n) :
    c ^ a n ≡ c ^ a (n - 1) [MOD n] := by
  have all (p e : ℕ) (hp : p.Prime) (pe : p ^ e ∣ n) :
      c ^ a n ≡ c ^ a (n - 1) [MOD p ^ e] := by
    cases e with
    | zero => simp [Nat.ModEq, Nat.mod_one]
    | succ e => exact localCongruence h hk hn c hp pe
  rcases le_total (c ^ a n) (c ^ a (n - 1)) with le | le
  · rw [Nat.modEq_iff_dvd' le, Nat.dvd_iff_prime_pow_dvd_dvd]
    exact fun p e hp pe => (Nat.modEq_iff_dvd' le).mp (all p e hp pe)
  · symm
    rw [Nat.modEq_iff_dvd' le, Nat.dvd_iff_prime_pow_dvd_dvd]
    exact fun p e hp pe => (Nat.modEq_iff_dvd' le).mp (all p e hp pe).symm

public theorem solution (h : Rule 10 a) (c n : ℕ) (_hc : 0 < c) (hn : 0 < n) :
    (n : ℤ) ∣ (c : ℤ) ^ a n - (c : ℤ) ^ a (n - 1) := by
  have d := Nat.modEq_iff_dvd.mp (congruence (by decide) h c n hn).symm
  rwa [Nat.cast_pow, Nat.cast_pow] at d

end Bariz.Turkey.MO2018.P3
