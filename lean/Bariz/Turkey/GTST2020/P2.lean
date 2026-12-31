module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.List.Range
import Mathlib.Data.List.Pairwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Turkey EGMO Team Selection Test 2020, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2001782p13994843)

## Restatement

For an integer $m>1$, let $p(m)$ be the number of distinct prime divisors
of $m$, and let $f(m)$ be the $\left\lfloor(p(m)+1)/2\right\rfloor$-th
smallest of these divisors. Find all positive integers $n$ satisfying
$$
f(n^2+2)+f(n^2+5)=2n-4.
$$

## Solution

We claim that $f(m)\le\sqrt m$ for composite $m$. This is clear for
a prime power. Otherwise $m$ has a prime divisor larger than $f(m)$,
and the product of these two primes divides $m$.

Neither $n^2+2$ nor $n^2+5$ can be prime, since then that term alone
would exceed $2n-4$. Suppose $n\ge9$. Both numbers are less than
$(n+1)^2$, so both terms are at most $n$.

Write $f(n^2+2)=n-i$. Then $n-i\mid i^2+2$. If $0\le i\le2$,
the divisor is at least $7$ and the dividend at most $6$, impossible.
Hence $f(n^2+2)\le n-3$. Similarly, writing $f(n^2+5)=n-j$ gives
$n-j\mid j^2+5$, so $j\ge2$. This gives a sum of at most $2n-5$,
a contradiction.

Checking $1\le n\le8$ leaves just $n=5$, which works since
$f(27)=f(30)=3$. $\square$
-/

namespace Bariz.Turkey.GTST2020.P2

/-- The range lists each candidate once in increasing order. -/
@[expose] public def primes (m : ℕ) :=
  (List.range (m + 1)).filter (fun p => p.Prime ∧ p ∣ m)

/-- The lower median, indexed from zero. -/
@[expose] public def f (m : ℕ) := (primes m)[((primes m).length - 1) / 2]?.getD 0

private lemma mem {p m : ℕ} (hm : 0 < m) : p ∈ primes m ↔ p.Prime ∧ p ∣ m := by
  simp only [primes, List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨And.right, fun h => ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hm h.2), h⟩⟩

private lemma bound {m : ℕ} (hm : 1 < m) (small : f m < m) :
    f m ∣ m ∧ f m ^ 2 ≤ m := by
  let i := ((primes m).length - 1) / 2
  have pos : 0 < m := by omega
  have hi : i < (primes m).length := by
    obtain ⟨p, hp, d⟩ := Nat.exists_prime_and_dvd hm.ne'
    obtain ⟨j, hj, _⟩ := List.mem_iff_getElem.mp ((mem pos).mpr ⟨hp, d⟩)
    unfold i
    omega
  have eq : f m = (primes m)[i] := by
    unfold f
    rw [List.getElem?_eq_getElem hi]
    rfl
  have info : (f m).Prime ∧ f m ∣ m := (mem pos).mp (eq ▸ List.getElem_mem hi)
  obtain ⟨prime, dvd⟩ := info
  refine ⟨dvd, ?_⟩
  by_cases next : i + 1 < (primes m).length
  · let q := (primes m)[i + 1]
    have sort : List.Pairwise (· < ·) (primes m) :=
      List.Pairwise.filter _ List.pairwise_lt_range
    have lt : f m < q := by
      rw [eq]
      exact List.pairwise_iff_getElem.mp sort _ _ hi next (Nat.lt_succ_self _)
    have qinfo : q.Prime ∧ q ∣ m := (mem pos).mp (List.getElem_mem next)
    have cop := prime.coprime_iff_not_dvd.mpr (fun e =>
      ((Nat.dvd_prime qinfo.1).mp e).elim prime.ne_one lt.ne)
    have := Nat.le_of_dvd pos (cop.mul_dvd_of_dvd_of_dvd dvd qinfo.2)
    rw [sq]
    exact (Nat.mul_le_mul_left _ lt.le).trans this
  · obtain ⟨t, ht⟩ := dvd
    have ne : t ≠ 1 := by
      intro eq1
      rw [eq1, mul_one] at ht
      exact small.ne ht.symm
    obtain ⟨p, hp, dp⟩ := Nat.exists_prime_and_dvd ne
    have pm : p ∣ m := by rw [ht]; exact dvd_mul_of_dvd_right dp _
    obtain ⟨j, hj, pe⟩ := List.mem_iff_getElem.mp ((mem pos).mpr ⟨hp, pm⟩)
    have ji : j = i := by unfold i at *; omega
    have same : f m = p := by rw [eq]; subst j; exact pe
    have tp : 0 < t := Nat.pos_of_ne_zero (by
      intro ht0
      rw [ht0, mul_zero] at ht
      omega)
    have le : f m ≤ t := same.trans_le (Nat.le_of_dvd tp dp)
    exact (pow_two (f m)).trans_le ((Nat.mul_le_mul_left _ le).trans_eq ht.symm)

private lemma gap {n c : ℕ} (hn : 9 ≤ n) (hc : 0 < c) (hc' : c ≤ 5)
    (small : f (n ^ 2 + c) < n ^ 2 + c) :
    6 < (n - f (n ^ 2 + c)) ^ 2 + c ∨ f (n ^ 2 + c) ≤ 6 := by
  obtain ⟨dvd, sq⟩ := bound (by nlinarith) small
  let p := f (n ^ 2 + c)
  let i := n - p
  have le : p ≤ n := by
    change p ^ 2 ≤ _ at sq
    by_contra! bad
    nlinarith
  have e : n ^ 2 + c = p * (p + 2 * i) + (i ^ 2 + c) := by
    have eq : n = p + i := (Nat.add_sub_of_le le).symm
    rw [eq]
    ring
  change p ∣ n ^ 2 + c at dvd
  rw [e] at dvd
  have d : p ∣ i ^ 2 + c := (Nat.dvd_add_right (dvd_mul_right _ _)).mp dvd
  have := Nat.le_of_dvd (show 0 < i ^ 2 + c by omega) d
  change 6 < i ^ 2 + c ∨ p ≤ 6
  omega

public theorem solution {n : ℕ} (hn : 0 < n) :
    f (n ^ 2 + 2) + f (n ^ 2 + 5) + 4 = 2 * n ↔ n = 5 := by
  by_cases small : n ≤ 8
  · interval_cases n <;> decide +kernel
  have big : 9 ≤ n := by omega
  constructor
  · intro h
    have lo := gap big (show 0 < 2 by decide) (by decide) (by nlinarith)
    have hi := gap big (show 0 < 5 by decide) (by decide) (by nlinarith)
    have a : f (n ^ 2 + 2) + 3 ≤ n := by
      by_contra! bad
      have := Nat.pow_le_pow_left (show n - f (n ^ 2 + 2) ≤ 2 by omega) 2
      omega
    have b : f (n ^ 2 + 5) + 2 ≤ n := by
      by_contra! bad
      have := Nat.pow_le_pow_left (show n - f (n ^ 2 + 5) ≤ 1 by omega) 2
      omega
    omega
  · omega

end Bariz.Turkey.GTST2020.P2
