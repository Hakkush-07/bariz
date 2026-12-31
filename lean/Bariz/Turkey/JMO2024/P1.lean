module

public import Mathlib.Data.Int.Init

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Turkey Junior Mathematical Olympiad 2024, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3466021p33505387)

## Restatement

Find all pairs of nonnegative integers $(a,b)$ such that $3^a 5^b - 2024$ is the square
of a positive integer.

## Solution

**Answer.** $(a,b)=(4,2)$.

Write $3^a 5^b - 2024 = c^2$. Since $8$ divides $2024$, the product $3^a 5^b$ is a
square modulo $8$. Both $3^2$ and $5^2$ are $1$ modulo $8$, so the product can only
be $1$, $3$, $5$ or $7$ modulo $8$. Of these, only $1$ is a square, and it occurs
only when both exponents are even.

Write $a = 2m$, $b = 2n$ and $x = 3^m 5^n$. Then $(x-c)(x+c) = 2024$. The two factors
have the same parity, so both are even. The possible pairs are $(2,1012)$, $(4,506)$,
$(22,92)$ and $(44,46)$. Their averages give $x = 507, 255, 57$ or $45$.

None of these values is divisible by $27$ or $25$. Hence $m \le 2$ and $n \le 1$,
giving
$45 \le x \le 3^2 \cdot 5 = 45$. Equality forces $m = 2$ and $n = 1$.
Thus $(a,b) = (4,2)$, which works since $3^4 5^2 - 2024 = 1^2$. $\square$
-/

namespace Bariz.Turkey.JMO2024.P1

lemma exponents_even {a b : ℕ} {c : ℤ} (h : (3 : ℤ) ^ a * 5 ^ b - 2024 = c ^ 2) :
    2 ∣ a ∧ 2 ∣ b := by
  have h8 := congrArg (fun z : ℤ => (z : ZMod 8)) h
  push_cast at h8
  rw [show (2024 : ZMod 8) = 0 by decide, sub_zero,
      pow_eq_pow_mod a (show (3 : ZMod 8) ^ 2 = 1 by decide),
      pow_eq_pow_mod b (show (5 : ZMod 8) ^ 2 = 1 by decide)] at h8
  -- Check the four possible parities against the eight residues of c.
  have parity : ∀ i j : Fin 2, ∀ t : ZMod 8,
      (3 : ZMod 8) ^ i.val * 5 ^ j.val = t ^ 2 → i.val = 0 ∧ j.val = 0 := by decide
  rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero]
  exact parity (Fin.ofNat 2 a) (Fin.ofNat 2 b) c h8

lemma possible_averages {u v x : ℤ} (hv : 0 < v) (huv : u ≤ v)
    (prod : u * v = 2024) (sum : u + v = 2 * x) :
    x ∈ ({45, 57, 255, 507} : Finset ℤ) := by
  -- The smaller factor is positive and its square is at most 2024.
  have hu : 0 < u := by nlinarith
  have small : u < 45 := by nlinarith
  simp only [Finset.mem_insert, Finset.mem_singleton]
  interval_cases u <;> omega

lemma identify_exponents {m n : ℕ}
    (h : (3 : ℤ) ^ m * 5 ^ n ∈ ({45, 57, 255, 507} : Finset ℤ)) :
    m = 2 ∧ n = 1 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  have hm : m < 3 := by
    by_contra! hm
    have : (27 : ℤ) ∣ 3 ^ m * 5 ^ n := dvd_mul_of_dvd_left (pow_dvd_pow (3 : ℤ) hm) _
    omega
  have hn : n < 2 := by
    by_contra! hn
    have : (25 : ℤ) ∣ 3 ^ m * 5 ^ n := dvd_mul_of_dvd_right (pow_dvd_pow (5 : ℤ) hn) _
    omega
  interval_cases m <;> interval_cases n <;> norm_num at h
  decide

/-- The only pair of exponents is $(4,2)$, with positive square root $1$. -/
public theorem solution (a b : ℕ) :
    (∃ c : ℤ, 0 < c ∧ (3 : ℤ) ^ a * 5 ^ b - 2024 = c ^ 2) ↔ a = 4 ∧ b = 2 := by
  constructor
  · rintro ⟨c, hc, h⟩
    obtain ⟨⟨m, rfl⟩, ⟨n, rfl⟩⟩ := exponents_even h
    let x := (3 : ℤ) ^ m * 5 ^ n
    have hx : 0 < x := by
      unfold x
      positivity
    have hsq : x ^ 2 - 2024 = c ^ 2 := by
      simpa only [x, mul_pow, ← pow_mul, Nat.mul_comm m 2, Nat.mul_comm n 2] using h
    have prod : (x - c) * (x + c) = 2024 := by
      rw [mul_comm, ← sq_sub_sq, ← hsq, sub_sub_cancel]
    have sum : (x - c) + (x + c) = 2 * x := by omega
    have values := possible_averages (by omega) (by omega) prod sum
    obtain ⟨rfl, rfl⟩ := identify_exponents values
    decide
  · rintro ⟨rfl, rfl⟩
    exact ⟨1, by decide, by decide⟩

end Bariz.Turkey.JMO2024.P1
