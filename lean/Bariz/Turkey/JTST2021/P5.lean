module

public import Mathlib.NumberTheory.Divisors
public import Mathlib.Algebra.Group.Even
import Mathlib.Algebra.Prime.Lemmas
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Linarith

/-!
# Turkey JBMO Team Selection Test 2021, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2571250p22074090)

## Restatement

Let $d(n)$ denote the number of positive divisors of $n$. Find all
positive integers $n$ for which no term of the sequence
$d(n),d(d(n)),\ldots$ is a perfect square.

## Solution

**Answer.** All numbers of the form $p^{q-1}$ with $p,q$ prime.

For such an $n$, the sequence starts with $q,2,2,\ldots$, so none of
its terms is a square. Notice that $n$ itself need not be a nonsquare.

Conversely, suppose that no term is a square. We claim that $d(n)$ is
prime. Indeed, $n=1$ does not work and $d(2)=2$. For $n>2$ we have
$d(n)<n$ since $n-1$ does not divide $n$. Hence by induction applied
to $d(n)$, the number $d(d(n))$ is prime.

Now if $d(m)=q$ is prime, then $m=p^{q-1}$ for some prime $p$.
This follows from $d(m)=(e_1+1)\cdots(e_r+1)$, where $e_i$ are
the positive exponents in the prime factorization of $m$. In particular,
either $q=2$ and $m$ is prime, or $q$ is odd and $m$ is a square.

Applying this to $m=d(n)$, which is not a square, proves the claim.
Applying it once more to $m=n$ gives the desired form. $\square$
-/

namespace Bariz.Turkey.JTST2021.P5

open Finset

@[expose] public def d (n : ℕ) := n.divisors.card

variable {n p q : ℕ}

private lemma at_prime (hp : p.Prime) : d p = 2 := by
  rw [d, hp.divisors, card_pair hp.ne_one.symm]

private lemma decreases (hn : 2 < n) : d n < n := by
  have sub : n.divisors ⊂ Ico 1 (n + 1) := by
    refine ⟨by simp only [Nat.divisors, filter_subset], ?_⟩
    intro all
    have mem := all (mem_Ico.mpr (show 1 ≤ n - 1 ∧ n - 1 < n + 1 by omega))
    have dvd := (Nat.mem_divisors.mp mem).1
    have le := Nat.le_of_dvd (show 0 < n - (n - 1) by omega) (Nat.dvd_sub dvd (dvd_refl _))
    omega
  simpa [d, Nat.card_Ico] using card_lt_card sub

/-- A prime divisor count forces just one prime factor. -/
private lemma prime_count (hn : 0 < n) (hp : Nat.Prime (d n)) :
    ∃ p : ℕ, p.Prime ∧ n = p ^ (d n - 1) := by
  have ne : n ≠ 1 := by
    rintro rfl
    exact hp.ne_one (by simp [d])
  obtain ⟨p, pp, dvd⟩ := Nat.exists_prime_and_dvd ne
  have mem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨pp, dvd, hn.ne'⟩
  let f := fun q => n.factorization q + 1
  have formula : d n = ∏ q ∈ n.primeFactors, f q := Nat.card_divisors hn.ne'
  have factor (q : ℕ) (hq : q ∈ n.primeFactors) : f q = d n := by
    have h : f q ∣ d n := by rw [formula]; exact dvd_prod_of_mem f hq
    have pos := (Nat.prime_of_mem_primeFactors hq).factorization_pos_of_dvd hn.ne'
      (Nat.mem_primeFactors.mp hq).2.1
    exact ((Nat.dvd_prime hp).mp h).resolve_left (by unfold f; omega)
  have only : n.primeFactors = {p} := by
    apply eq_singleton_iff_unique_mem.mpr
    refine ⟨mem, ?_⟩
    intro q hq
    by_contra diff
    have h : f q * f p ∣ d n := by
      have sub := insert_subset hq (singleton_subset_iff.mpr mem)
      have div := prod_dvd_prod_of_subset _ _ f sub
      rw [prod_insert (by simpa using diff), prod_singleton] at div
      exact formula.symm ▸ div
    rw [factor p mem, factor q hq] at h
    have := Nat.le_of_dvd hp.pos h
    nlinarith [hp.two_le]
  have form := Nat.prod_primeFactors_pow_factorization hn.ne'
  rw [only, prod_singleton] at form
  have e : n.factorization p + 1 = d n := factor p mem
  exact ⟨p, pp, by rw [← e, Nat.add_sub_cancel]; exact form⟩

private lemma first_prime (hn : 0 < n) (avoid : ∀ k : ℕ, 0 < k → ¬IsSquare (d^[k] n)) :
    Nat.Prime (d n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have nonsq : ¬IsSquare (d n) := avoid 1 (by decide)
    by_cases one : n = 1
    · subst n
      exact (nonsq ⟨1, by simp [d]⟩).elim
    by_cases two : n = 2
    · rw [two, at_prime Nat.prime_two]
      exact Nat.prime_two
    have pos : 0 < d n := card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn.ne'⟩
    have prime := ih (d n) (decreases (by omega)) pos
      (fun k _ => by rw [← Function.iterate_succ_apply]; exact avoid (k + 1) (by omega))
    obtain ⟨p, pp, e⟩ := prime_count pos prime
    by_cases eq : d (d n) = 2
    · rw [eq, show 2 - 1 = 1 by decide, pow_one] at e
      exact e.symm ▸ pp
    obtain ⟨j, hj⟩ := prime.odd_of_ne_two eq
    refine (nonsq ?_).elim
    refine ⟨p ^ j, ?_⟩
    rw [hj, Nat.add_sub_cancel, two_mul, pow_add] at e
    exact e

public theorem solution {n : ℕ} (hn : 0 < n) :
    (∀ k : ℕ, 0 < k → ¬IsSquare (d^[k] n)) ↔
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p ^ (q - 1) := by
  constructor
  · intro h
    have prime := first_prime hn h
    obtain ⟨p, pp, e⟩ := prime_count hn prime
    exact ⟨p, _, pp, prime, e⟩
  · rintro ⟨p, q, pp, pq, rfl⟩ k hk
    have e : d (p ^ (q - 1)) = q := by
      rw [d, Nat.divisors_prime_pow pp, card_map, card_range, Nat.sub_add_cancel pq.pos]
    obtain _ | k := k
    · omega
    rw [Function.iterate_succ_apply, e]
    cases k with
    | zero => exact (Nat.prime_iff.mp pq).not_isSquare
    | succ k =>
      rw [Function.iterate_succ_apply, at_prime pq, Function.iterate_fixed (at_prime Nat.prime_two)]
      exact (Nat.prime_iff.mp Nat.prime_two).not_isSquare

end Bariz.Turkey.JTST2021.P5
