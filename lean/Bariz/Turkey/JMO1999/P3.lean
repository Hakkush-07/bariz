module

public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring

/-!
# Turkey Junior Mathematical Olympiad 1999, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h517020p2908472)

## Restatement

Let $d(n)$ be the largest odd divisor of the positive integer $n$. Compute
$$
d(1)+d(2)+\cdots+d(2^{99}).
$$

## Solution

Write $S(m)=\sum_{i=1}^m d(i)$. Since $d(2i)=d(i)$ and $d(2i-1)=2i-1$,
$$
S(2m)=S(m)+1+3+\cdots+(2m-1)=S(m)+m^2.
$$
Starting with $S(1)=1$ and doubling $99$ times gives
$$
S(2^{99})=1+\sum_{j=0}^{98}4^j=\frac{4^{99}+2}{3}.
$$
$\square$

## Formalization

The notation $\operatorname{ordCompl}[2]\,n$ denotes the odd part of $n$,
obtained by dividing out the largest power of two dividing $n$.
-/

namespace Bariz.Turkey.JMO1999.P3

open Finset

private lemma odd_term (m : ℕ) : ordCompl[2] (2 * m + 1) = 2 * m + 1 := by
  have ne : ¬ 2 ∣ 2 * m + 1 := by omega
  rw [Nat.factorization_eq_zero_of_not_dvd ne, pow_zero, Nat.div_one]

private lemma double (m : ℕ) :
    ∑ i ∈ range (2 * m), ordCompl[2] (i + 1) =
      (∑ i ∈ range m, ordCompl[2] (i + 1)) + m ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega,
      sum_range_succ, sum_range_succ, ih, sum_range_succ, odd_term,
      show 2 * m + 1 + 1 = 2 * (m + 1) by omega, Nat.ordCompl_mul,
      show ordCompl[2] 2 = 1 by rw [Nat.Prime.factorization_self Nat.prime_two]; decide, one_mul]
    ring

private lemma formula (k : ℕ) :
    3 * (∑ i ∈ range (2 ^ k), ordCompl[2] (i + 1)) = 4 ^ k + 2 := by
  induction k with
  | zero => rw [pow_zero, sum_range_one, Nat.factorization_one]; decide
  | succ k ih =>
    rw [pow_succ', double, mul_add, ih, ← pow_mul, mul_comm k, pow_mul, pow_succ]
    change 4 ^ k + 2 + 3 * 4 ^ k = 4 ^ k * 4 + 2
    ring

public theorem solution :
    ∑ i ∈ range (2 ^ 99), ordCompl[2] (i + 1) = (4 ^ 99 + 2) / 3 := by
  rw [← formula, Nat.mul_div_cancel_left _ (by decide)]

end Bariz.Turkey.JMO1999.P3
