module

public import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Prime.Infinite

/-!
# Turkey Mathematical Olympiad 2017, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1580664p9752280)

## Restatement

Let $d(n)$ be the number of distinct prime divisors of $n$. Prove that for each
positive integer $n$ there exist positive integers $k,m$ such that
$$
k-m=n\qquad\text{and}\qquad d(k)-d(m)=1.
$$

## Solution

Let $p$ be the smallest prime which does not divide $n$. Take
$$
k=pn,\qquad m=(p-1)n.
$$
Every prime divisor of $p-1$ is smaller than $p$ and hence divides $n$.
Thus $m$ has the same prime divisors as $n$, whereas $k$ has exactly one
more, namely $p$. Also $k-m=n$, as desired. $\square$
-/

namespace Bariz.Turkey.MO2017.P4

open Finset

public theorem solution (n : ℕ) (hn : 0 < n) :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k = m + n ∧
      k.primeFactors.card = m.primeFactors.card + 1 := by
  have existsPrime : ∃ p : ℕ, p.Prime ∧ ¬p ∣ n := by
    obtain ⟨p, hp, h⟩ := Nat.exists_infinite_primes (n + 1)
    exact ⟨p, h, fun hd => (Nat.not_le_of_lt hp) (Nat.le_of_dvd hn hd)⟩
  let p := Nat.find existsPrime
  obtain ⟨hp, hpn⟩ : p.Prime ∧ ¬p ∣ n := Nat.find_spec existsPrime
  have hpred : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have sub : (p - 1).primeFactors ⊆ n.primeFactors := by
    intro q hq
    obtain ⟨hq, hd, _⟩ := Nat.mem_primeFactors.mp hq
    have small : q < p := lt_of_le_of_lt (Nat.le_of_dvd hpred hd) (by omega)
    exact Nat.mem_primeFactors.mpr
      ⟨hq, Classical.byContradiction fun h => Nat.find_min existsPrime small ⟨hq, h⟩, hn.ne'⟩
  refine ⟨p * n, (p - 1) * n, Nat.mul_pos hp.pos hn, Nat.mul_pos hpred hn, ?_, ?_⟩
  · rw [← Nat.succ_mul, show (p - 1).succ = p by omega]
  · have fresh : p ∉ n.primeFactors := fun h => hpn (Nat.mem_primeFactors.mp h).2.1
    rw [Nat.primeFactors_mul hp.ne_zero hn.ne', Nat.primeFactors_mul hpred.ne' hn.ne',
      union_eq_right.mpr sub, hp.primeFactors, singleton_union, card_insert_of_notMem fresh]

end Bariz.Turkey.MO2017.P4
