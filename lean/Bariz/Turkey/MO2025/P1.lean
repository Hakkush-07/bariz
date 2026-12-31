module

public import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Turkey Mathematical Olympiad 2025, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3733881p36710205)

## Restatement

Find all triples of positive integers $(a,b,c)$ such that
$$
2^a+a^2-b^2,\qquad 2^b+b^2-c^2,\qquad 2^c+c^2-a^2
$$
are perfect squares.

## Solution

**Answer.** $(2k,2k,2k)$ for any positive integer $k$.

Taking $t\ge0$, write $2^a+a^2=b^2+t^2$. If $a$ is odd, reducing modulo $3$ shows that
exactly one of $a,b$ is divisible by $3$. This cannot happen around a cycle
of length three, so at least one entry is even.

If $a=2k$, then $b,t$ are even by reduction modulo $4$. The next even square
after $(2^k)^2$ is $(2^k+2)^2$. For $k=1,2,3,4$ we have $k^2\le2^k+1$. For $k\ge4$ the
stronger inequality $k^2\le 2^k$ follows by induction, since $(k+1)^2\le2k^2$. Hence,
as $b>0$,
$t^2<(2^k+2)^2$. Thus $t\le 2^k$ and $b\ge a$. Repeating this around the
cycle gives $a=b=c$. Conversely, every positive even common value works. $\square$
-/

namespace Bariz.Turkey.MO2025.P1

variable {a b c : ℕ}

/-- Move the subtracted square to the right to work in the natural numbers. -/
@[expose] public def Step (a b : ℕ) : Prop := ∃ t : ℕ, 2 ^ a + a ^ 2 = b ^ 2 + t ^ 2

lemma odd_step (ha : Odd a) (h : Step a b) : (3 ∣ a ↔ ¬ 3 ∣ b) := by
  obtain ⟨k, rfl⟩ := ha
  obtain ⟨t, ht⟩ := h
  have e := congrArg (fun n : ℕ => (n : ZMod 3)) ht
  push_cast at e
  rw [pow_succ, pow_mul, show (2 : ZMod 3) ^ 2 = 1 by decide, one_pow, one_mul] at e
  have test : ∀ x y z : ZMod 3, 2 + x ^ 2 = y ^ 2 + z ^ 2 → (x = 0 ↔ y ≠ 0) := by decide
  rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff]
  push_cast
  exact test _ _ _ e

lemma square_bound (k : ℕ) : k ^ 2 ≤ 2 ^ k + 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ 2]
    by_cases h : k < 3
    · have cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases cases with rfl | rfl | rfl <;> decide
    have hk : 3 ≤ k := by omega
    nlinarith [Nat.mul_le_mul_right k hk]

lemma even_step (ha : Even a) (pa : 0 < a) (pb : 0 < b) (h : Step a b) :
    Even b ∧ a ≤ b := by
  obtain ⟨k, rfl⟩ := ha
  obtain ⟨t, ht⟩ := h
  have pos : k ≠ 0 := by omega
  rw [pow_add, ← sq] at ht
  have even : Even (2 ^ k : ℕ) := Even.pow_of_ne_zero (by decide) pos
  have e := congrArg (fun n : ℕ => (n : ZMod 4)) ht
  obtain ⟨u, hu⟩ := even
  rw [hu] at e
  push_cast at e
  have test : ∀ x y z w : ZMod 4, (x+x)^2 + (y+y)^2 = z^2 + w^2 →
      2 * z = 0 ∧ 2 * w = 0 := by decide
  obtain ⟨hb, he⟩ := test _ _ _ _ e
  have parity (n : ℕ) (hn : 2 * (n : ZMod 4) = 0) : Even n := by
    have hd : 4 ∣ 2 * n := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; exact hn)
    rw [even_iff_two_dvd]
    omega
  refine ⟨parity b hb, ?_⟩
  have bound : t < 2 ^ k + 2 := by
    apply lt_of_pow_lt_pow_left₀ 2 (by omega)
    nlinarith [square_bound k]
  obtain ⟨v, hv⟩ := parity t he
  have le : t ≤ 2 ^ k := by omega
  nlinarith

lemma cycle_even (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ab : Step a b) (bc : Step b c) (ca : Step c a) : Even a := by
  by_contra oa
  have oc : ¬Even c := fun ec => oa (even_step ec hc ha ca).1
  have ob : ¬Even b := fun eb => oc (even_step eb hb hc bc).1
  have x := odd_step (Nat.not_even_iff_odd.mp oa) ab
  have y := odd_step (Nat.not_even_iff_odd.mp ob) bc
  have z := odd_step (Nat.not_even_iff_odd.mp oc) ca
  tauto

public theorem solution (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Step a b ∧ Step b c ∧ Step c a ↔ a = b ∧ b = c ∧ Even a := by
  constructor
  · rintro ⟨ab, bc, ca⟩
    have ea := cycle_even ha hb hc ab bc ca
    obtain ⟨eb, le₁⟩ := even_step ea ha hb ab
    obtain ⟨ec, le₂⟩ := even_step eb hb hc bc
    have le₃ := (even_step ec hc ha ca).2
    exact ⟨by omega, by omega, ea⟩
  · rintro ⟨rfl, rfl, k, rfl⟩
    have h : Step (k + k) (k + k) := ⟨2 ^ k, by rw [pow_add, sq (2 ^ k), add_comm]⟩
    exact ⟨h, h, h⟩

end Bariz.Turkey.MO2025.P1
