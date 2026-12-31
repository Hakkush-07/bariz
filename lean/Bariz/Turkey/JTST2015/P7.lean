module

public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Int.Basic
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Turkey JBMO Team Selection Test 2015, Problem 7

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1261233p6547720)

## Restatement

Among all triples $(m,n,k)$ of positive integers such that
$$
|m^k-n!|\le n,
$$
find the maximum value of $n/m$.

Proposed by Melih Üçer

## Solution

**Answer.** $2$, attained at $m=1,n=2$ for every positive $k$.

Suppose $n>2m$. For $n=3$ we would have $m=1$, which fails, so $n\ge4$.
We cannot have $m^k=n!$, since $m+1$ divides $n!$ and is relatively prime
to $m$.

Write $d=|m^k-n!|$. Since $1\le d\le n$, we may write $n!=dv$.
Among the factors of $n!$, at least one of $m,2m$ is different from $d$.
Hence $m\mid v$. Also $v\ge(n-1)!>2$.

Now $m^k=d(v\pm1)$. But $v\pm1$ is greater than one and relatively
prime to $m$, a contradiction. $\square$

## Formalization

For positive $m$ the comparison $n/m\le2$ is equivalent to $n\le2m$.
-/

namespace Bariz.Turkey.JTST2015.P7

open Finset Nat

private lemma twoFactors {n a b : ℕ} (ha : 0 < a) (hb : 0 < b) (na : a ≤ n)
    (nb : b ≤ n) (ne : a ≠ b) : a * b ∣ n ! := by
  have sub : ({a-1, b-1} : Finset ℕ) ⊆ range n := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rw [mem_range]
    omega
  have dvd := prod_dvd_prod_of_subset _ _ (fun i : ℕ => i + 1) sub
  rw [prod_range_add_one_eq_factorial, prod_insert, prod_singleton,
    Nat.sub_add_cancel ha, Nat.sub_add_cancel hb] at dvd
  · exact dvd
  · simp only [mem_singleton]
    omega

private lemma impossible {m n k d : ℕ} (hm : 0 < m) (hn : 4 ≤ n) (big : 2 * m < n)
    (hd : 0 < d) (le : d ≤ n)
    (diff : m ^ k = n ! + d ∨ m ^ k + d = n !) : False := by
  have prod : d * m ∣ n ! := by
    by_cases e : d = m
    · exact (Nat.mul_dvd_mul_left d (dvd_mul_left m 2)).trans
        (twoFactors hd (by omega) le big.le (by omega))
    exact twoFactors hd hm le (by omega) e
  obtain ⟨v, eq⟩ := Nat.dvd_factorial hd le
  have mv : m ∣ v := Nat.dvd_of_mul_dvd_mul_left hd (eq ▸ prod)
  have large : 2 < v := by
    have lt : 2 * n < n ! := by
      obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      have ht : 2 < t ! := lt_of_lt_of_le (by omega) (Nat.self_le_factorial t)
      rw [factorial_succ, mul_comm 2]
      exact Nat.mul_lt_mul_of_pos_left ht (by omega)
    by_contra! bad
    have := Nat.mul_le_mul le bad
    nlinarith
  have absurdFactor (w : ℕ) (hw : 1 < w) (co : w.Coprime v) (e : m ^ k = d * w) :
      False := by
    have dw : w ∣ m ^ k := by rw [e]; exact dvd_mul_left w d
    have := ((co.of_dvd_right mv).pow_right k).eq_one_of_dvd dw
    omega
  rcases diff with more | less
  · exact absurdFactor (v + 1) (by omega) (Nat.coprime_self_add_left.mpr (coprime_one_left _))
      (by rw [more, eq, mul_add, mul_one])
  · refine absurdFactor (v - 1) (by omega)
      ((Nat.coprime_self_sub_left (by omega)).mpr (coprime_one_left _)) ?_
    rw [Nat.mul_sub, mul_one, ← eq, ← less, Nat.add_sub_cancel]

@[expose] public def Valid (m n k : ℕ) : Prop :=
  0 < m ∧ 0 < n ∧ 0 < k ∧ |(m : ℤ) ^ k - n.factorial| ≤ (n : ℤ)

public theorem solution :
    (∀ m n k, Valid m n k → n ≤ 2 * m) ∧ ∃ m n k, Valid m n k ∧ n = 2 * m := by
  refine ⟨?_, 1, 2, 1, by unfold Valid; decide, rfl⟩
  rintro m n k ⟨hm, _, _, h⟩
  rw [← Int.natCast_pow, abs_le] at h
  by_contra! big
  have hn : 4 ≤ n := by
    by_contra! small
    have he : m = 1 := by omega
    have hn : n = 3 := by omega
    rw [he, hn, one_pow] at h
    norm_num [factorial] at h
  rcases lt_trichotomy (m ^ k) (n !) with lt | eq | gt
  · exact impossible (k := k) (d := n.factorial - m ^ k) hm hn big (by omega) (by omega)
      (.inr (by omega))
  · have co : (m + 1).Coprime m := Nat.coprime_self_add_left.mpr (coprime_one_left _)
    have := (co.pow_right k).eq_one_of_dvd (eq.symm ▸ dvd_factorial (by omega) (by omega))
    omega
  · exact impossible (k := k) (d := m ^ k - n.factorial) hm hn big (by omega) (by omega)
      (.inl (by omega))

end Bariz.Turkey.JTST2015.P7
