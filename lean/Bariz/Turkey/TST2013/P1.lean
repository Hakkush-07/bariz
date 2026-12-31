module

public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime

/-!
# Turkey Team Selection Test 2013, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h527839p2999862)

## Restatement

Let $\phi(n)$ be the number of positive integers less than $n$ that are
relatively prime to $n$. Find all pairs of positive integers $(m,n)$ satisfying
$$
2^n+(n-\phi(n)-1)!=n^m+1.
$$

## Solution

**Answer.** $(2,2)$ and $(2,4)$.

The value $n=1$ fails. If $n$ is prime, the equation gives $2^n=n^m$,
so $n=2$ and $m=2$.

Now let $p$ be the smallest prime divisor of a composite $n$ and write
$n=pk$, where $k\ge p$. The multiples $p,2p,\ldots,(k-1)p$ are counted
among the $n-\phi(n)-1$ positive integers below $n$ not coprime to it.
If $k>p$, the factorial is therefore divisible by $p$, so
$2^n\equiv1\pmod p$. This excludes $p=2$. By Fermat's little theorem,
the order of $2$ modulo $p$ divides both $n$ and $p-1$. These are coprime
by the choice of $p$, which would give $2\equiv1\pmod p$, impossible.

Thus $n=p^2$ and the factorial is $(p-1)!$. For $p\ge5$ the left side
is divisible by $4$, whereas $n^m+1\equiv2\pmod4$. For $p=3$ we get
$9^m=513$, which lies strictly between $9^2$ and $9^3$. Finally $p=2$
gives $4^m=16$ and $m=2$. Both listed pairs work. $\square$
-/

namespace Bariz.Turkey.TST2013.P1

open Finset

/-- With the strict upper bound in the problem, the count at 1 is zero. -/
@[expose] public def phi (n : ℕ) := if n = 1 then 0 else n.totient

variable {m n p k : ℕ}

private lemma multiples (hp : p.Prime) (e : n = p * k) : n.totient + k ≤ n := by
  let S := (range k).image (p * ·)
  let T := (range n).filter n.Coprime
  have card : S.card = k := by
    exact (card_image_of_injOn (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h)).trans
      (card_range k)
  have dis : Disjoint T S := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i, _, rfl⟩ := mem_image.mp hy
    have c : p.Coprime (p * i) :=
      Nat.Coprime.coprime_dvd_left (show p ∣ n from ⟨k, e⟩) (mem_filter.mp hx).2
    exact hp.ne_one (c.eq_one_of_dvd (dvd_mul_right p i))
  have sub : T ∪ S ⊆ range n := by
    apply union_subset (filter_subset _ _)
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    rw [mem_range, e]
    exact Nat.mul_lt_mul_of_pos_left (mem_range.mp hi) hp.pos
  have h := card_le_card sub
  rw [card_union_of_disjoint dis, card, card_range] at h
  exact h

private lemma order (hp : p.Prime) (minp : p = n.minFac) (hn : 1 < n) :
    (2 : ZMod p) ^ n ≠ 1 := by
  intro e
  have : Fact p.Prime := ⟨hp⟩
  have nz : (2 : ZMod p) ≠ 0 := by
    intro h
    rw [h, zero_pow (by omega)] at e
    exact zero_ne_one e
  have d := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)
  have h2 := hp.two_le
  have c : n.Coprime (p - 1) := Nat.coprime_of_lt_minFac (by omega) (by omega)
  have one := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one e) d
  rw [c.gcd_eq_one] at one
  have impossible : (2 : ZMod p) = 1 := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one one)
  exact one_ne_zero (α := ZMod p) (by
    rw [← sub_eq_zero] at impossible
    rw [show (2 : ZMod p) - 1 = 1 by ring] at impossible
    exact impossible)

private lemma square (hp : p.Prime)
    (h : 2 ^ (p * p) + (p * p - (p * p).totient - 1).factorial = (p * p) ^ m + 1) :
    m = 2 ∧ p * p = 4 := by
  have d : p * p - (p * p).totient - 1 = p - 1 := by
    rw [← sq, Nat.totient_prime_pow_succ hp 1, pow_one, sq, Nat.mul_sub, mul_one]
    have := Nat.mul_le_mul_left p hp.one_lt
    omega
  rw [d] at h
  rcases hp.eq_two_or_odd with rfl | odd
  · exact ⟨Nat.pow_right_injective (a := 4) (by decide)
      (show 4 ^ m = 4 ^ 2 by norm_num [Nat.factorial] at h ⊢; omega), rfl⟩
  have h2 := hp.two_le
  by_cases three : p = 3
  · subst p
    norm_num [Nat.factorial] at h
    rcases le_or_gt m 2 with le | gt
    · have := Nat.pow_le_pow_right (by decide : 0 < 9) le
      omega
    · have := Nat.pow_le_pow_right (by decide : 0 < 9) gt
      omega
  have big : 5 ≤ p := by omega
  have div : 4 ∣ 2 ^ (p * p) := pow_dvd_pow 2 (show 2 ≤ p * p by nlinarith)
  have df := Nat.dvd_factorial (by decide : 0 < 4) (show 4 ≤ p - 1 by omega)
  have sp : p * p ≡ 1 [MOD 4] := by
    have hp4 : p ≡ 1 [MOD 4] ∨ p ≡ 3 [MOD 4] := by unfold Nat.ModEq; omega
    rcases hp4 with e | e <;> exact (e.mul e).trans (by decide)
  have pow := sp.pow m
  rw [one_pow] at pow
  unfold Nat.ModEq at pow
  omega

public theorem solution (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    2 ^ n + (n - phi n - 1).factorial = n ^ m + 1 ↔
      m = 2 ∧ (n = 2 ∨ n = 4) := by
  constructor
  · intro h
    by_cases e : n = 1
    · simp [e, phi] at h
    have hn1 : 1 < n := by omega
    rw [phi, ite_eq_right e] at h
    let p := n.minFac
    have hp : p.Prime := Nat.minFac_prime e
    have h2 := hp.two_le
    obtain ⟨k, ek⟩ := (show p ∣ n from Nat.minFac_dvd n)
    by_cases prime : n.Prime
    · rw [Nat.totient_prime prime, show n - (n - 1) - 1 = 0 by omega,
        Nat.factorial_zero, Nat.add_right_cancel_iff] at h
      have d := prime.dvd_of_dvd_pow (show n ∣ 2 ^ n by rw [h]; exact dvd_pow_self _ hm.ne')
      have eq := (Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp d
      rw [eq] at h ⊢
      exact ⟨Nat.pow_right_injective (a := 2) (by decide) h.symm, .inl rfl⟩
    have ge : p ≤ k := by
      have sq : p ^ 2 ≤ n := Nat.minFac_sq_le_self hn prime
      nlinarith
    rcases ge.eq_or_lt with rfl | gt
    · rw [ek] at h ⊢
      have s := square hp h
      exact ⟨s.1, .inr s.2⟩
    have count := multiples hp ek
    have d := Nat.dvd_factorial hp.pos (show p ≤ n - n.totient - 1 by omega)
    have z := (ZMod.natCast_eq_zero_iff _ _).mpr d
    have np := (ZMod.natCast_eq_zero_iff n p).mpr ⟨k, ek⟩
    have e := congrArg (fun x : ℕ => (x : ZMod p)) h
    push_cast at e
    rw [z, np, zero_pow hm.ne', add_zero, zero_add] at e
    exact (order hp rfl hn1 e).elim
  · rintro ⟨rfl, rfl | rfl⟩ <;> decide

end Bariz.Turkey.TST2013.P1
