module

public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.Ring

/-!
# Turkey Mathematical Olympiad 2011, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h451253p2537633)

## Restatement

Let $a_1=5$ and $a_{n+1}=a_n^3-2a_n^2+2$ for all $n\ge1$.
A prime $p\equiv3\pmod4$ divides $a_{2011}+1$. Prove that $p=3$.

## Solution

Since $a_1-2=3$ and $a_{n+1}-2=a_n^2(a_n-2)$, we have $a_n-2=3t^2$
for some integer $t$ at every step. Thus $p\mid3(t^2+1)$ for $n=2011$.
But $-1$ is not a square modulo a prime congruent to $3$ modulo $4$.
Hence $p\mid3$, giving $p=3$. $\square$
-/

namespace Bariz.Turkey.MO2011.P4

variable {a : ℕ → ℤ} (first : a 1 = 5)
  (step : ∀ n ≥ 1, a (n + 1) = a n ^ 3 - 2 * a n ^ 2 + 2)

include first step

private lemma form {n : ℕ} (hn : 1 ≤ n) : ∃ t : ℤ, a n - 2 = 3 * t ^ 2 := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨1, by rw [first]; decide⟩
  | succ n hn ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨a n * t, ?_⟩
    rw [step n hn, mul_pow, ← mul_assoc, mul_comm 3, mul_assoc, ← ht]
    ring

private lemma onlyThree {p n : ℕ} (hn : 1 ≤ n) (hp : p.Prime) (hr : p % 4 = 3)
    (hd : (p : ℤ) ∣ a n + 1) : p = 3 := by
  obtain ⟨t, ht⟩ := form first step hn
  have : Fact p.Prime := ⟨hp⟩
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd
  rw [show a n + 1 = 3 * (t ^ 2 + 1) by rw [mul_add, ← ht]; ring] at hz
  push_cast at hz
  rcases mul_eq_zero.mp hz with h | h
  · have d : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h)
    exact (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp d
  · exact (ZMod.mod_four_ne_three_of_sq_eq_neg_one (eq_neg_of_add_eq_zero_left h) hr).elim

public theorem solution {p : ℕ} (hp : p.Prime) (hr : p % 4 = 3)
    (hd : (p : ℤ) ∣ a 2011 + 1) : p = 3 :=
  onlyThree first step (by decide : 1 ≤ 2011) hp hr hd

end Bariz.Turkey.MO2011.P4
