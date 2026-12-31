module

public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Order.Preorder.Finite
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

/-!
# Akdeniz University Mathematical Olympiad 1999, High Schools 1 and 2, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1192213p5819752)

## Restatement

Prove that there are infinitely many positive integers of the form $1999k+1$,
with $k$ a positive integer, whose decimal digits are all equal.

## Solution

In fact, $1999$ can be replaced by any positive integer $m$ coprime to $10$.

Let $R_n$ be the number consisting of $n$ ones. We have $9R_n=10^n-1$.
For every positive multiple $n$ of $\varphi(9m)$, Euler's theorem gives
$$
10^n\equiv1\pmod{9m}.
$$
Thus $m\mid R_n$, so $R_{n+1}=10R_n+1\equiv1\pmod m$.
As $n$ grows we get arbitrarily long such numbers. $\square$
-/

namespace Bariz.Turkey.Akdeniz1999.P1_2_1

/-- A string of n ones in base ten. -/
private def repunit : ℕ → ℕ
  | 0 => 0
  | n + 1 => 1 + 10 * repunit n

private lemma digits (n : ℕ) : Nat.digits 10 (repunit n) = List.replicate n 1 := by
  induction n with
  | zero => simp [repunit]
  | succ n ih =>
    rw [repunit, Nat.digits_add 10 (by decide) _ _ (by decide) (Or.inl one_ne_zero), ih,
      List.replicate_succ]

private lemma formula (n : ℕ) : 9 * repunit n + 1 = 10 ^ n := by
  induction n with
  | zero => simp [repunit]
  | succ n ih => rw [repunit, pow_succ, ← ih]; ring

private lemma size (n : ℕ) : n ≤ repunit n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => rw [repunit]; omega

@[expose] public def Candidates (m : ℕ) : Set ℕ :=
  {x | (∃ k : ℕ, 0 < k ∧ x = m * k + 1) ∧
    ∃ n : ℕ, 0 < n ∧ Nat.digits 10 x = List.replicate n 1}

public lemma repunits (m : ℕ) (hm : 0 < m) (h : Nat.Coprime 10 m) :
    (Candidates m).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro B
  let n := (9 * m).totient * (B + 1)
  have large : B < n :=
    lt_of_lt_of_le (Nat.lt_succ_self B)
      (Nat.le_mul_of_pos_left _ (Nat.totient_pos.mpr (Nat.mul_pos (by decide) hm)))
  have cop : Nat.Coprime 10 (9 * m) := Nat.Coprime.mul_right (by decide) h
  have cong : 10 ^ n ≡ 1 [MOD 9 * m] := by
    rw [show n = (9 * m).totient * (B + 1) from rfl, pow_mul]
    simpa using (Nat.ModEq.pow_totient cop).pow (B + 1)
  rw [← formula] at cong
  have dvd : 9 * m ∣ 9 * repunit n := by
    simpa using (Nat.modEq_iff_dvd' (by omega)).mp cong.symm
  obtain ⟨k, hk⟩ : m ∣ repunit n := Nat.dvd_of_mul_dvd_mul_left (by decide) dvd
  have big := size n
  have pos : 0 < k := by
    by_contra! zero
    rw [Nat.eq_zero_of_le_zero zero, mul_zero] at hk
    omega
  refine ⟨repunit (n + 1), ⟨⟨10 * k, by omega, ?_⟩, n + 1, by omega, digits _⟩, ?_⟩
  · rw [repunit, hk]
    ring
  · exact large.trans_le ((Nat.le_succ _).trans (size _))

public theorem solution : (Candidates 1999).Infinite :=
  repunits 1999 (by decide) (by decide)

end Bariz.Turkey.Akdeniz1999.P1_2_1
