module

public import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2018, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1615889p10101638)

## Restatement

Prove that for any integers $a,b$ there exists a positive integer $n$ such
that $n^2+an+b$ has at least $2018$ distinct prime divisors.

## Solution

Put $P(x)=x^2+ax+b$. We can start with any positive integer $n$ large
enough that $P(n)>0$ and $2n+a>0$. Write $m=P(n)$ and replace $n$ by
$n+m^2$. Then
$$
P(n+m^2)=m\big(1+m(2n+a+m^2)\big).
$$
The factor in parentheses is greater than $1$ and is coprime to $m$.
Hence all the old prime divisors remain and at least one new prime
divisor appears. The two initial inequalities still hold, so we can
repeat this step as often as we wish. $\square$
-/

namespace Bariz.Turkey.TST2018.P1

open Finset

private lemma morePrimes (m t : ℕ) (hm : 0 < m) (ht : 0 < t) :
    m.primeFactors.card + 1 ≤ (m * (1 + m * t)).primeFactors.card := by
  have h : 1 < 1 + m * t := by have := Nat.mul_pos hm ht; omega
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd h.ne'
  have fresh : p ∉ m.primeFactors := by
    intro old
    have dvd := dvd_mul_of_dvd_left (Nat.mem_primeFactors.mp old).2.1 t
    exact hp.not_dvd_one ((Nat.dvd_add_left dvd).mp hd)
  rw [Nat.primeFactors_mul hm.ne' (by omega), ← card_insert_of_notMem fresh]
  apply card_le_card
  intro q hq
  rcases mem_insert.mp hq with rfl | old
  · exact mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩)
  · exact mem_union_left _ old

private theorem construct (a b : ℤ) (k : ℕ) :
    ∃ (n : ℤ) (m : ℕ), 0 < n ∧ 0 < 2 * n + a ∧ 0 < m ∧
      n ^ 2 + a * n + b = m ∧ k ≤ m.primeFactors.card := by
  induction k with
  | zero =>
    let n : ℤ := a.natAbs + (b.natAbs : ℤ) + 2
    have hn : 0 < n := by unfold n; omega
    have hn' : 1 ≤ n + a := by unfold n; omega
    have h : 0 < n ^ 2 + a * n + b := by
      have hb : 0 < n + b := by unfold n; omega
      nlinarith [mul_le_mul_of_nonneg_left hn' hn.le]
    exact ⟨n, (n ^ 2 + a * n + b).toNat, hn, by omega, by omega, by omega, Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨n, m, hn, ha, hm, eq, count⟩ := ih
    let t := (2 * n + a + (m : ℤ) ^ 2).toNat
    have hs : 0 ≤ (m : ℤ) ^ 2 := sq_nonneg _
    have ht : 0 < t := by unfold t; omega
    have ht' : (t : ℤ) = 2 * n + a + (m : ℤ) ^ 2 := by unfold t; omega
    refine ⟨n + m ^ 2, m * (1 + m * t), by omega, by omega,
      Nat.mul_pos hm (by omega), ?_, (Nat.succ_le_succ count).trans (morePrimes m t hm ht)⟩
    push_cast
    rw [ht']
    linarith

public theorem solution (a b : ℤ) :
    ∃ n : ℤ, 0 < n ∧ 2018 ≤ (n ^ 2 + a * n + b).natAbs.primeFactors.card := by
  obtain ⟨n, m, hn, _, _, eq, h⟩ := construct a b 2018
  exact ⟨n, hn, by simpa [eq] using h⟩

end Bariz.Turkey.TST2018.P1
