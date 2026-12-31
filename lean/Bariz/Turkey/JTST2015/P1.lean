module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime

/-!
# Turkey JBMO Team Selection Test 2015, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1261232p6547708)

## Restatement

Find all quadruples $(p,q,r,n)$ of positive integers such that $p,q$ are
primes, $3\nmid p+q$, and
$$
p+q=r(p-q)^n.
$$

Proposed by Şahin Emrah

## Solution

**Answer.** For every positive integer $k$ we have
$$
(3,2,5,k),\qquad (2,3,5,2k).
$$
The remaining quadruples are
$$
(3,5,2,2),\qquad(5,3,4,1),\qquad(5,3,2,2),\qquad(5,3,1,3).
$$

Since $p-q$ divides $p+q$ and $3\nmid p+q$, we also have $3\nmid p-q$.
Any two nonzero residues modulo $3$ are equal or opposite, so one of the
primes must be $3$.

Writing $s$ for the other prime, we have $s-3\mid s+3$, so $s-3\mid6$.
This leaves $s=2,5$. If $s=2$ then $r=5$ and if $s=5$ then $r\cdot2^n=8$.
In both cases $n$ must be even when $p<q$. These conditions give exactly
the listed solutions. $\square$
-/

namespace Bariz.Turkey.JTST2015.P1

private lemma other {s : ℕ} (hs : s.Prime) (d : (s : ℤ) - 3 ∣ 6) : s = 2 ∨ s = 5 := by
  have lo := hs.two_le
  have hi : s ≤ 9 := by have := Int.le_of_dvd (by decide) d; omega
  interval_cases s <;>
    first | decide | exact absurd hs (by decide) | exact absurd d (by decide)

private lemma smallPower {r : ℤ} {n : ℕ} (hr : 0 < r) (e : 8 = r * 2 ^ n) : n ≤ 3 := by
  by_contra! hn
  have h₁ := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) (show 4 ≤ n by omega)
  have h₂ := le_mul_of_one_le_left (show 0 ≤ (2 : ℤ) ^ n by positivity) (show 1 ≤ r by omega)
  linarith

public theorem solution (p q : ℕ) (r : ℤ) (n : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hr : 0 < r) (hn : 0 < n) :
    (¬3 ∣ p + q) ∧ (p : ℤ) + q = r * ((p : ℤ) - q) ^ n ↔
    (p = 3 ∧ q = 2 ∧ r = 5) ∨
    (p = 2 ∧ q = 3 ∧ r = 5 ∧ Even n) ∨
    (p = 3 ∧ q = 5 ∧ r = 2 ∧ n = 2) ∨
    (p = 5 ∧ q = 3 ∧ ((r = 4 ∧ n = 1) ∨ (r = 2 ∧ n = 2) ∨ (r = 1 ∧ n = 3))) := by
  constructor
  · rintro ⟨nd, eq⟩
    have d : (p : ℤ) - q ∣ (p : ℤ) + q := by
      rw [eq]
      exact dvd_mul_of_dvd_right (dvd_pow_self _ hn.ne') _
    have diff : ¬(3 : ℤ) ∣ (p : ℤ) - q := fun h => nd (by exact_mod_cast h.trans d)
    have three : p = 3 ∨ q = 3 := by
      have : 3 ∣ p ∨ 3 ∣ q := by
        by_contra! bad
        have p' : p % 3 = 1 ∨ p % 3 = 2 := by omega
        have q' : q % 3 = 1 ∨ q % 3 = 2 := by omega
        clear eq d
        rcases p' with h | h <;> rcases q' with j | j <;> omega
      exact this.imp (hp.dvd_iff_eq (by decide)).mp (hq.dvd_iff_eq (by decide)).mp
    rcases three with rfl | rfl
    · have d6 : (q : ℤ) - 3 ∣ 6 := by
        norm_num at d
        have dd := Int.dvd_add d (dvd_refl ((3 : ℤ) - q))
        rw [show (3 : ℤ) + q + (3 - q) = 6 by omega] at dd
        rw [← neg_sub]
        exact Int.neg_dvd.mpr dd
      rcases other hq d6 with rfl | rfl
      · norm_num at eq
        exact .inl ⟨rfl, rfl, eq.symm⟩
      · change (8 : ℤ) = r * (-2) ^ n at eq
        have hi := smallPower hr (n := n) (by
          rcases Nat.even_or_odd n with h | h
          · rwa [h.neg_pow] at eq
          rw [h.neg_pow, mul_neg] at eq
          have : 0 < r * 2 ^ n := by positivity
          linarith)
        clear nd d d6 diff
        interval_cases n <;> norm_num at eq <;> simp <;> omega
    · have d6 : (p : ℤ) - 3 ∣ 6 := by
        norm_num at d
        have dd := Int.dvd_sub d (dvd_refl ((p : ℤ) - 3))
        rwa [show (p : ℤ) + 3 - (p - 3) = 6 by omega] at dd
      rcases other hp d6 with rfl | rfl
      · change (5 : ℤ) = r * (-1) ^ n at eq
        rcases Nat.even_or_odd n with even | odd
        · rw [even.neg_pow, one_pow, mul_one] at eq
          exact .inr (.inl ⟨rfl, rfl, eq.symm, even⟩)
        · rw [odd.neg_pow, one_pow] at eq
          linarith
      · change (8 : ℤ) = r * 2 ^ n at eq
        have hi := smallPower hr eq
        clear nd d d6 diff
        interval_cases n <;> norm_num at eq <;> simp <;> omega
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, even⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩)
    · norm_num
    · norm_num [even.neg_pow]
    all_goals decide

end Bariz.Turkey.JTST2015.P1
