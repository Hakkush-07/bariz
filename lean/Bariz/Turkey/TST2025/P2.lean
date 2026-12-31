module

public import Mathlib.Data.Nat.Factors

import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2025, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3529928p34307815)

## Restatement

For each positive integer $n$, let $\gamma(n)$ be the number of prime
factors of $n$ counted with multiplicity, with $\gamma(1)=0$.
Let $(x_i)$ be an infinite arithmetic sequence of positive integers.
If for some integer $a>1$ the sequence $\bigl(\gamma(a^{x_i}-1)\bigr)$
is also arithmetic, prove that $(x_i)$ is constant.

## Solution

Index both sequences from zero. Their common differences $d,e$ are nonnegative
integers, since neither sequence can decrease forever. Suppose $d>0$.
Write $b=x_0$ and $t=a^b$. At index $br$ we have $x_{br}=b(dr+1)$, so
$$
a^{x_{br}}-1=(t-1)S,\qquad S=1+t+\cdots+t^{dr}.
$$
Counting prime factors with multiplicity gives
$$
\gamma(S)=\gamma(a^{x_{br}}-1)-\gamma(a^{x_0}-1)=ebr.
$$
For $r>0$ we have $S>1$, so $\gamma(S)$ is a positive multiple of $r$.

We will force $\gamma(S)<r$ by making every prime factor of $S$ large.
Choose $M=t^{d+1}$ and $r=M!$. Suppose a prime $p\le M$ divides $S$.
Then $t^{dr+1}\equiv1\pmod p$, so $p\nmid t$. Since $p-1$ divides $r$,
Fermat's little theorem gives $t^{dr}\equiv1\pmod p$. Hence $t\equiv1\pmod p$.
But $p$ also divides $r$, giving $S\equiv dr+1\equiv1\pmod p$, a contradiction.

Thus every prime factor of $S$ exceeds $M$. Multiplying them gives
$$
M^{\gamma(S)}\le S\le (t-1)S<t^{dr+1}\le t^{(d+1)r}=M^r.
$$
This contradicts $\gamma(S)\ge r$. Therefore $d=0$. $\square$
-/

namespace Bariz.Turkey.TST2025.P2

open Finset

/-- The number of prime factors counted with multiplicity. -/
@[expose] public def gamma (n : ℕ) : ℕ := n.primeFactorsList.length

/-- Index the first term by zero. The common difference is initially an integer. -/
@[expose] public def IsArithmetic (x : ℕ → ℕ) : Prop :=
  ∃ d : ℤ, ∀ i, (x (i + 1) : ℤ) - x i = d

variable {a t d p m n : ℕ}

/-- An infinite sequence of natural numbers cannot keep decreasing. -/
lemma IsArithmetic.form {x : ℕ → ℕ} (h : IsArithmetic x) :
    ∃ d : ℕ, ∀ i, x i = x 0 + d * i := by
  obtain ⟨d, step⟩ := h
  have formula (i : ℕ) : (x i : ℤ) = x 0 + d * i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.cast_succ, mul_add, mul_one]
      have := step i
      omega
  have nonneg : 0 ≤ d := by
    by_contra! neg
    have bad := formula (x 0 + 1)
    rw [Nat.cast_succ] at bad
    have := mul_le_mul_of_nonneg_right (show d ≤ -1 by omega)
      (show 0 ≤ (x 0 : ℤ) + 1 by omega)
    omega
  refine ⟨d.toNat, fun i => ?_⟩
  apply Int.ofNat_inj.mp
  rw [Nat.cast_add, Nat.cast_mul, Int.toNat_of_nonneg nonneg]
  exact formula i

/-- The prime factors of a product are those of both factors, with repetitions. -/
lemma gamma_mul (hm : 0 < m) (hn : 0 < n) : gamma (m * n) = gamma m + gamma n := by
  simpa [gamma] using (Nat.perm_primeFactorsList_mul hm.ne' hn.ne').length_eq

/-- The new factor when the exponent of t grows from 1 to n+1. -/
def series (t n : ℕ) : ℕ := ∑ i ∈ range (n + 1), t ^ i

lemma factor (ht : 1 < t) (n : ℕ) :
    t ^ (n + 1) - 1 = series t n * (t - 1) :=
  (geom_sum_mul_of_one_le ht.le _).symm

lemma one_lt_series (ht : 1 < t) (hn : 0 < n) : 1 < series t n := by
  rw [series, geom_sum_succ']
  exact lt_of_lt_of_le (one_lt_pow₀ ht hn.ne') (Nat.le_add_right _ _)

/-- If both p and p−1 divide n, the geometric sum through tⁿ cannot vanish modulo p. -/
lemma avoids_prime (t : ℕ) (hp : p.Prime) (h₁ : p ∣ n) (h₂ : p - 1 ∣ n) :
    ¬p ∣ series t n := by
  have : Fact p.Prime := ⟨hp⟩
  intro divides
  have zero := (ZMod.natCast_eq_zero_iff _ _).mpr divides
  rw [series, Nat.cast_sum] at zero
  simp only [Nat.cast_pow] at zero
  -- Multiplying by t−1 gives t^(n+1) = 1 in the field.
  have power : (t : ZMod p) ^ (n + 1) = 1 := by
    rw [← sub_eq_zero, ← geom_sum_mul, zero, zero_mul]
  have ne : (t : ZMod p) ≠ 0 := by
    intro eq
    rw [pow_succ, eq, mul_zero] at power
    exact zero_ne_one power
  -- Fermat gives t^n = 1, so t = 1.
  have prev : (t : ZMod p) ^ n = 1 := by
    obtain ⟨k, hk⟩ := h₂
    rw [hk, pow_mul, ZMod.pow_card_sub_one_eq_one ne, one_pow]
  rw [pow_succ, prev, one_mul] at power
  -- But the sum of n+1 copies of 1 is 1 modulo p.
  rw [power, one_geom_sum, Nat.cast_succ, (ZMod.natCast_eq_zero_iff _ _).mpr h₁,
    zero_add] at zero
  exact one_ne_zero zero

/-- If every prime factor of m is at least M, multiplying them gives M^γ(m) ≤ m. -/
lemma product_bound {M : ℕ} (hm : 0 < m)
    (large : ∀ p : ℕ, p.Prime → p ∣ m → M ≤ p) : M ^ gamma m ≤ m := by
  calc
    _ ≤ m.primeFactorsList.prod := List.pow_length_le_prod _ _ fun p hp =>
      large p (Nat.prime_of_mem_primeFactorsList hp) (Nat.dvd_of_mem_primeFactorsList hp)
    _ = m := Nat.prod_primeFactorsList hm.ne'

/-- At r = M!, every prime factor of the geometric sum is greater than M. -/
lemma large_prime {M : ℕ} (hp : p.Prime) (div : p ∣ series t (d * M.factorial)) : M < p := by
  by_contra! small
  have dvd₁ := Nat.dvd_factorial hp.pos small
  have dvd₂ := Nat.dvd_factorial (Nat.sub_pos_of_lt hp.one_lt) ((Nat.sub_le p 1).trans small)
  exact avoids_prime t hp (dvd_mul_of_dvd_right dvd₁ d) (dvd_mul_of_dvd_right dvd₂ d) div

/-- For some r, the prime factor count increases by a positive amount less than r. -/
public theorem small_increment (ht : 1 < t) (hd : 0 < d) :
    ∃ r : ℕ, gamma (t - 1) < gamma (t ^ (d * r + 1) - 1) ∧
      gamma (t ^ (d * r + 1) - 1) < gamma (t - 1) + r := by
  let M := t ^ (d + 1)
  let r := M.factorial
  have hr : 0 < r := Nat.factorial_pos _
  have ht' : 0 < t := by omega
  have big : 1 < series t (d * r) := one_lt_series ht (Nat.mul_pos hd hr)
  have pos : 0 < series t (d * r) := by omega
  have upper : series t (d * r) < M ^ r := by
    calc
      _ ≤ series t (d * r) * (t - 1) := Nat.le_mul_of_pos_right _ (by omega)
      _ = t ^ (d * r + 1) - 1 := (factor ht _).symm
      _ < t ^ (d * r + 1) := Nat.sub_lt (pow_pos ht' _) Nat.one_pos
      _ ≤ t ^ ((d + 1) * r) := Nat.pow_le_pow_right ht' (by rw [add_mul, one_mul]; omega)
      _ = M ^ r := pow_mul _ _ _
  have lower : M ^ gamma (series t (d * r)) ≤ series t (d * r) :=
    product_bound pos fun _ hp div => (large_prime hp div).le
  have few : gamma (series t (d * r)) < r := by
    by_contra! ge
    have hm : 0 < M := pow_pos ht' _
    exact upper.not_ge ((Nat.pow_le_pow_right hm ge).trans lower)
  have positive : 0 < gamma (series t (d * r)) :=
    List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil _).mpr big)
  refine ⟨r, ?_⟩
  rw [factor ht, gamma_mul pos (by omega)]
  omega

public theorem solution (x : ℕ → ℕ) (pos : ∀ i, 0 < x i) (hx : IsArithmetic x)
    (ha : 1 < a) (hg : IsArithmetic (fun i => gamma (a ^ x i - 1))) :
    ∀ i, x i = x 0 := by
  obtain ⟨d, first⟩ := hx.form
  obtain ⟨e, second⟩ := hg.form
  suffices d = 0 by
    intro i
    rw [first i, this, zero_mul, add_zero]
  by_contra ne
  -- At index x₀r the exponent is x₀(dr+1).
  obtain ⟨r, more, less⟩ := small_increment (one_lt_pow₀ ha (pos 0).ne') (Nat.pos_of_ne_zero ne)
  have index : x (x 0 * r) = x 0 * (d * r + 1) := by
    rw [first (x 0 * r)]
    ring
  have step := second (x 0 * r)
  rw [index, pow_mul, ← mul_assoc] at step
  -- A positive multiple of r cannot be smaller than r.
  have positive : 0 < e * x 0 * r := by omega
  have lower : r ≤ e * x 0 * r := Nat.le_mul_of_pos_left r (Nat.pos_of_mul_pos_right positive)
  omega

end Bariz.Turkey.TST2025.P2
