module

public import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

/-!
# Turkey JBMO Team Selection Test 2014, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h594595p3526775)

## Restatement

Find all pairs $(m,n)$ of positive integers satisfying $m^6+5n^2=m+n^3$.

## Solution

**Answer.** $(1,5)$ and $(3,11)$.

Since $m^6\ge m$, we have $n\ge5$. Also $m<n$, as otherwise
$m^6-m\ge n^6-n>n^3-5n^2$.

If $n\ge12$, then
$$
(n-2)^3<n^3-5n^2+m=(m^2)^3<(n-1)^3.
$$
Indeed, the middle expression exceeds $(n-2)^3$ by $n(n-12)+8+m$,
and $(n-1)^3$ exceeds it by $2n^2+3n-1-m$. This is impossible, so
$5\le n\le11$. Substituting these seven values gives precisely the two
pairs above. $\square$
-/

namespace Bariz.Turkey.JTST2014.P3

public theorem solution (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    m ^ 6 + 5 * n ^ 2 = m + n ^ 3 ↔ (m = 1 ∧ n = 5) ∨ (m = 3 ∧ n = 11) := by
  constructor
  · intro h
    have hn5 : 5 ≤ n := by
      have hh : m ≤ m ^ 6 := Nat.le_self_pow (by decide) _
      by_contra! lt
      interval_cases n <;> norm_num at h <;> omega
    have mn : m < n := by
      by_contra! le
      have ge : n ^ 3 ≤ m ^ 3 := Nat.pow_le_pow_left le 3
      have bound : m ^ 3 + m ≤ m ^ 6 := by
        nlinarith [Nat.le_self_pow (by decide : 3 ≠ 0) m]
      nlinarith
    have hn11 : n ≤ 11 := by
      by_contra! big
      rcases le_or_gt (m ^ 2 + 2) n with lo | hi
      · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 2 ≤ n by omega)
        have c := Nat.pow_le_pow_left (show m ^ 2 ≤ k by omega) 3
        subst n
        nlinarith [Nat.mul_le_mul_left k (show 10 ≤ k by omega)]
      · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 1 ≤ n by omega)
        have c := Nat.pow_le_pow_left (show k ≤ m ^ 2 by omega) 3
        subst n
        nlinarith
    have hm10 : m ≤ 10 := by omega
    have hm3 : m ≤ 3 := by
      by_contra! big
      have ge := Nat.pow_le_pow_left big 6
      have le := Nat.pow_le_pow_left hn11 3
      norm_num at ge le
      omega
    interval_cases m <;> interval_cases n <;> norm_num at *
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

end Bariz.Turkey.JTST2014.P3
