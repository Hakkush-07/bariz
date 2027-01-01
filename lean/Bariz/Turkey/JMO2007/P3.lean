module

public import Mathlib.NumberTheory.Divisors
public import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Turkey Junior Mathematical Olympiad 2007, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h517359p2910519)

## Restatement

Find the odd positive integers less than $2007$ whose positive divisors
have odd sum.

## Solution

**Answer.** $1^2,3^2,5^2,\ldots,43^2$.

All divisors of an odd number are odd. Pair each divisor $d$ of $n$
with $n/d$. Each pair has even sum, and a divisor remains unpaired
precisely when $n$ is a square. As $43^2<2007<45^2$, this gives the
answer. $\square$
-/

namespace Bariz.Turkey.JMO2007.P3

open Finset

private lemma mod_two {m : ℕ} : Odd m ↔ (m : ZMod 2) = 1 := by
  rw [Nat.odd_iff, ← Nat.cast_one (R := ZMod 2), ZMod.natCast_eq_natCast_iff]
  rfl

private lemma pairs {n : ℕ} (hn : Odd n) {S : Finset ℕ} (sub : S ⊆ n.divisors)
    (closed : ∀ d ∈ S, n / d ∈ S) (free : ∀ d ∈ S, n / d ≠ d) :
    ∑ d ∈ S, (d : ZMod 2) = 0 := by
  refine sum_involution (fun d _ => n / d) ?_ (fun d hd _ => free d hd) closed ?_
  · intro d hd
    have h := Nat.mul_div_cancel' (Nat.mem_divisors.mp (sub hd)).1
    obtain ⟨a, b⟩ := Nat.odd_mul.mp (h.symm ▸ hn : Odd (d * (n / d)))
    rw [mod_two.mp a, mod_two.mp b]
    decide
  · intro d hd
    obtain ⟨dv, ne⟩ := Nat.mem_divisors.mp (sub hd)
    exact Nat.div_div_self dv ne

public theorem parity {n : ℕ} (h : Odd n) :
    Odd (∑ d ∈ n.divisors, d) ↔ ∃ k : ℕ, n = k ^ 2 := by
  have pos := Nat.pos_of_ne_zero (by intro he; simp [he] at h : n ≠ 0)
  have closed (d) (hd : d ∈ n.divisors) : n / d ∈ n.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1, pos.ne'⟩
  rw [mod_two, Nat.cast_sum]
  constructor
  · intro hs
    by_contra bad
    have e := pairs h Subset.rfl closed (by
      intro d hd eq
      have hh := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
      exact bad ⟨d, by rw [eq, ← sq] at hh; exact hh.symm⟩)
    exact zero_ne_one (e.symm.trans hs)
  · rintro ⟨k, hk⟩
    have hd : k ∈ n.divisors := Nat.mem_divisors.mpr
      ⟨by rw [hk, sq]; exact dvd_mul_right _ _, pos.ne'⟩
    have fixed : n / k = k := by rw [hk, sq, Nat.mul_div_cancel_left _ (by nlinarith)]
    have odd := (Nat.odd_mul.mp (show Odd (k * k) by rw [← sq, ← hk]; exact h)).1
    rw [← add_sum_erase _ _ hd, mod_two.mp odd]
    have sum0 := pairs h (erase_subset k n.divisors) (by
      intro d hd'
      obtain ⟨ne, ha⟩ := mem_erase.mp hd'
      refine mem_erase.mpr ⟨?_, closed _ ha⟩
      intro he
      have hh := Nat.div_div_self (Nat.mem_divisors.mp ha).1 pos.ne'
      rw [he, fixed] at hh
      exact ne hh.symm) (by
      intro d hd' he
      obtain ⟨ne, ha⟩ := mem_erase.mp hd'
      have hh := Nat.mul_div_cancel' (Nat.mem_divisors.mp ha).1
      rw [he, hk, ← sq] at hh
      exact ne ((Nat.pow_left_inj (by decide : 2 ≠ 0)).mp hh))
    rw [sum0, add_zero]

public theorem solution {n : ℕ} (hn : Odd n) (h : n < 2007) :
    Odd (∑ d ∈ n.divisors, d) ↔ ∃ k : ℕ, Odd k ∧ k ≤ 43 ∧ n = k ^ 2 := by
  rw [parity hn]
  constructor
  · rintro ⟨k, rfl⟩
    rw [sq, Nat.odd_mul] at hn
    have : k < 45 := by nlinarith
    rw [Nat.odd_iff] at hn
    exact ⟨k, Nat.odd_iff.mpr hn.1, by omega, rfl⟩
  · rintro ⟨k, _, _, hk⟩
    exact ⟨k, hk⟩

end Bariz.Turkey.JMO2007.P3
