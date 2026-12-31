module

public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Squarefree

/-!
# Turkey Mathematical Olympiad 2024, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3463946p33476789)

## Restatement

For each integer $n \ge 2$, let $f(n)$ be the product of its distinct prime divisors.
For example, $f(5)=5$, $f(8)=2$ and $f(12)=6$. Let $a_1,a_2,\ldots$ be a sequence
of positive integers with $a_1 \ge 2$ and $a_{n+1}=a_n+f(a_n)$ for all $n \ge 1$.
Prove that every prime divides some term of the sequence.

## Solution

Write $r_n=f(a_n)$ and $b_n=a_n/r_n$. Then
$$
a_{n+1}=r_n(b_n+1).
$$
Every prime factor of $a_n$ persists in $a_{n+1}$, so $r_n \mid r_{n+1}$.
Dividing by $r_{n+1}$ gives $b_{n+1}\le b_n+1$. The quotient can drop,
but on its way up it cannot skip an integer.

**Claim.** The sequence $b_n$ reaches every integer $M\ge a_1$.

*Proof.* If it missed $M$, then
$b_1\le a_1\le M$ and the step bound would give $b_n<M$ for every $n$.
Every prime factor of $a_1$ is at most $M$, and each new prime factor
divides $b_n+1\le M$. Thus $r_n$ is a product of distinct integers from
$1,\ldots,M$, so $r_n\mid M!$. This would bound every term by
$a_n=r_n b_n\le M!\cdot M$, yet $a_n\ge n$ since each step adds at least one.
$\square$

Take $M=p a_1$. When $b_k=M$, we have $p\mid b_k\mid a_k$.
The same argument works for any positive integer in place of $p$. $\square$
-/

namespace Bariz.Turkey.MO2024.P3

/-- Each prime divisor occurs exactly once in the product. -/
@[expose] public def f (x : ℕ) : ℕ := ∏ p ∈ x.primeFactors, p

def quotient (x : ℕ) : ℕ := x / f x

lemma f_pos (x : ℕ) : 0 < f x :=
  Finset.prod_pos fun _ hp => Nat.pos_of_mem_primeFactors hp

lemma factor_quotient (x : ℕ) : f x * quotient x = x :=
  Nat.mul_div_cancel' (Nat.prod_primeFactors_dvd x)

lemma factor_step (x : ℕ) : x + f x = f x * (quotient x + 1) := by
  rw [Nat.mul_add, Nat.mul_one, factor_quotient]

/-- The old primes persist. Any new prime must come from the quotient plus one. -/
lemma next_primes (x : ℕ) :
    (x + f x).primeFactors = x.primeFactors ∪ (quotient x + 1).primeFactors := by
  rw [factor_step, Nat.primeFactors_mul (f_pos x).ne' (Nat.succ_ne_zero _),
    f, Nat.primeFactors_prod_primeFactors]

lemma quotient_step (x : ℕ) : quotient (x + f x) ≤ quotient x + 1 := by
  have subset : x.primeFactors ⊆ (x + f x).primeFactors := by
    rw [next_primes]
    exact Finset.subset_union_left
  have divides : f x ∣ f (x + f x) := Finset.prod_dvd_prod_of_subset _ _ _ subset
  calc
    quotient (x + f x) ≤ (x + f x) / f x :=
      Nat.div_le_div_left (Nat.le_of_dvd (f_pos _) divides) (f_pos x)
    _ = quotient x + 1 := by rw [factor_step, Nat.mul_div_cancel_left _ (f_pos x)]

/-- If the quotient is below $M$, all new primes divide $M!$. -/
lemma factorial_step {x M : ℕ} (old : f x ∣ M.factorial) (small : quotient x < M) :
    f (x + f x) ∣ M.factorial := by
  have ne := Nat.factorial_ne_zero M
  apply (Nat.prod_primeFactors_dvd_iff ne).mpr
  rw [next_primes]
  exact Finset.union_subset ((Nat.prod_primeFactors_dvd_iff ne).mp old)
    (Nat.primeFactors_mono (Nat.dvd_factorial (Nat.succ_pos _) small) ne)

variable {a : ℕ → ℕ} (start : 2 ≤ a 1) (step : ∀ n ≥ 1, a (n + 1) = a n + f (a n))
include start step

lemma index_le_term (n : ℕ) (hn : 1 ≤ n) : n ≤ a n := by
  induction n, hn using Nat.le_induction with
  | base => exact le_trans (by decide : 1 ≤ 2) start
  | succ n hn ih =>
    rw [step n hn]
    exact Nat.add_le_add ih (f_pos _)

lemma quotient_reaches {M : ℕ} (hM : a 1 ≤ M) : ∃ k ≥ 1, quotient (a k) = M := by
  by_contra! miss
  have bounds (n : ℕ) (hn : 1 ≤ n) : quotient (a n) < M ∧ f (a n) ∣ M.factorial := by
    induction n, hn using Nat.le_induction with
    | base =>
      exact ⟨Nat.lt_of_le_of_ne ((Nat.div_le_self _ _).trans hM) (miss 1 le_rfl),
        (Nat.prod_primeFactors_dvd _).trans (Nat.dvd_factorial (by omega) hM)⟩
    | succ n hn ih =>
      refine ⟨Nat.lt_of_le_of_ne ?_ (miss _ (Nat.le_succ_of_le hn)), ?_⟩
      · rw [step n hn]
        exact (quotient_step _).trans ih.1
      · rw [step n hn]
        exact factorial_step ih.2 ih.1
  -- At the first index above the proposed bound the term would already be too large.
  let k := M.factorial * M + 1
  obtain ⟨small, divides⟩ := bounds k (Nat.succ_pos _)
  apply Nat.not_succ_le_self (M.factorial * M)
  calc
    k ≤ a k := index_le_term start step k (Nat.succ_pos _)
    _ = f (a k) * quotient (a k) := (factor_quotient _).symm
    _ ≤ M.factorial * M := Nat.mul_le_mul (Nat.le_of_dvd (Nat.factorial_pos _) divides) small.le

/-- In fact every positive integer divides some term. -/
public theorem multiple_of_positive (d : ℕ) (hd : 0 < d) : ∃ k ≥ 1, d ∣ a k := by
  obtain ⟨k, hk, eq⟩ := quotient_reaches start step (Nat.le_mul_of_pos_left (a 1) hd)
  have h : d ∣ quotient (a k) := eq.symm ▸ Nat.dvd_mul_right d (a 1)
  exact ⟨k, hk, h.trans (Nat.div_dvd_of_dvd (Nat.prod_primeFactors_dvd _))⟩

/-- Every prime divides a term with positive index. -/
public theorem solution (p : ℕ) (hp : p.Prime) : ∃ k ≥ 1, p ∣ a k :=
  multiple_of_positive start step p hp.pos

end Bariz.Turkey.MO2024.P3
