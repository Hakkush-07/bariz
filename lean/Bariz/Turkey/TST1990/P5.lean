module

public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Order.Bounds.Defs
import Mathlib.Data.Nat.Choose.Factorization

/-!
# Turkey Team Selection Test 1990, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h553555p3215962)

## Restatement

Let $b_m$ be the exponent of $2$ in $m!$, so that $2^{b_m}\mid m!$
and $2^{b_m+1}\nmid m!$. Find the least $m$ such that $m-b_m=1990$.

## Solution

Write $m=\sum_{i=0}^r a_i2^i$ in binary. Counting the multiples of
$2,4,8,\ldots$ in $1,\ldots,m$ counts each factor of $2$ exactly once.
Hence
$$
b_m=\sum_{j\ge1}\left\lfloor\frac{m}{2^j}\right\rfloor
   =\sum_{i=0}^r a_i\sum_{j=1}^i 2^{i-j}
   =\sum_{i=0}^r a_i(2^i-1).
$$
Thus $m-b_m=\sum_i a_i$ counts the ones in the binary expansion of $m$.
The smallest integer with $1990$ ones places them in the $1990$ lowest
positions. It is $1+2+\cdots+2^{1989}=2^{1990}-1$. $\square$
-/

namespace Bariz.Turkey.TST1990.P5

private lemma count (m : ℕ) : m - m.factorial.factorization 2 = (Nat.digits 2 m).sum := by
  have h := Nat.sub_one_mul_factorization_factorial (n := m) Nat.prime_two
  have := Nat.digit_sum_le 2 m
  omega

private lemma lower (m : ℕ) : 2 ^ (Nat.digits 2 m).sum ≤ m + 1 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases h : m = 0
    · simp [h]
    have := ih (m / 2) (by omega)
    rw [Nat.digits_def' (by decide : 1 < 2) (Nat.pos_of_ne_zero h), List.sum_cons]
    rcases Nat.mod_two_eq_zero_or_one m with he | ho
    · rw [he, zero_add]
      omega
    · rw [ho, add_comm, pow_succ]
      omega

private lemma ones (k : ℕ) : (Nat.digits 2 (2 ^ k - 1)).sum = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := Nat.two_pow_pos k
    rw [pow_succ, show 2 ^ k * 2 - 1 = 1 + 2 * (2 ^ k - 1) by omega,
      Nat.digits_add 2 (by decide) 1 _ (by decide) (.inl one_ne_zero), List.sum_cons,
      ih, add_comm]

private lemma minimum (k : ℕ) :
    IsLeast {m : ℕ | m - m.factorial.factorization 2 = k} (2 ^ k - 1) := by
  refine ⟨(count _).trans (ones k), fun m hm ↦ ?_⟩
  have h : (Nat.digits 2 m).sum = k := (count m).symm.trans hm
  have := lower m
  rw [h] at this
  omega

public theorem solution :
    IsLeast {m : ℕ | m - m.factorial.factorization 2 = 1990} (2 ^ 1990 - 1) :=
  minimum 1990

end Bariz.Turkey.TST1990.P5
