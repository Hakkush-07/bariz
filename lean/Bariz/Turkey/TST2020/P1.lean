module

public import Mathlib.Data.Nat.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2020, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2026347p14263626)

## Restatement

Find all pairs of positive integers $(a,b)$ such that
$$
\frac{a^3+b^3}{ab+4}=2020.
$$

## Solution

Put $s=a+b$. We have
$$
s(s^2-3ab)=2020(ab+4).
$$
Now $a^3\equiv(-b)^3\pmod p$ for $p=2,5,101$. In each case
$3\mid2p-1$, so raising both sides to the power $(2p-1)/3$ and using
Fermat's little theorem gives $a\equiv-b\pmod p$. Thus $1010\mid s$.

Since $4ab\le s^2$, we get
$$
s^3\le2020(s^2+16).
$$
Hence $s<3030$, leaving $s=1010$ or $2020$. But
$$
(3s+2020)ab=s^3-8080,
$$
which would give $5ab=1010^2-8$ in the first case, impossible modulo $5$.

Thus $s=2020$ and $ab=1010^2-1$. It follows that $\{a,b\}=\{1009,1011\}$
and both orders work. $\square$
-/

namespace Bariz.Turkey.TST2020.P1

private lemma recover {p k : ℕ} [Fact p.Prime] (h : 3 * k + 1 = 2 * p)
    (x : ZMod p) : (x ^ 3) ^ k = x := by
  by_cases hx : x = 0
  · have pos : 0 < k := by omega
    rw [hx, zero_pow (by decide : 3 ≠ 0), zero_pow pos.ne']
  apply mul_right_cancel₀ hx
  rw [← pow_mul, ← pow_succ, h, mul_comm 2 p, pow_mul, ZMod.pow_card, sq]

private lemma divisor {a b p k : ℕ} (hp : p.Prime) (hk : 3 * k + 1 = 2 * p)
    (d : p ∣ a ^ 3 + b ^ 3) : p ∣ a + b := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.natCast_eq_zero_iff] at d ⊢
  push_cast at d ⊢
  have cubes : (a : ZMod p) ^ 3 = (-(b : ZMod p)) ^ 3 := by
    rw [show (-(b : ZMod p)) ^ 3 = -(b ^ 3 : ZMod p) by ring]
    exact eq_neg_of_add_eq_zero_left d
  have eq := congrArg (fun z : ZMod p => z ^ k) cubes
  simpa only [recover hk, eq_neg_iff_add_eq_zero] using eq

public theorem solution {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    a ^ 3 + b ^ 3 = 2020 * (a * b + 4) ↔
      (a = 1009 ∧ b = 1011) ∨ (a = 1011 ∧ b = 1009) := by
  constructor
  · intro h
    have two := divisor (a := a) (b := b) Nat.prime_two (k := 1) (by decide) (by omega)
    have five := divisor (a := a) (b := b) (p := 5) (k := 3) (by norm_num) (by decide) (by omega)
    have last := divisor (a := a) (b := b) (p := 101) (k := 67) (by norm_num)
      (by decide) (by omega)
    have eq : (a + b) ^ 3 = (3 * (a + b) + 2020) * (a * b) + 8080 := by linarith
    have amgm : 4 * (a * b) ≤ (a + b) ^ 2 := by
      rcases le_total a b with le | le
      · nlinarith [Nat.mul_le_mul_right a le, Nat.mul_le_mul_right b le,
          Nat.mul_le_mul_left (b - a) le]
      · nlinarith [Nat.mul_le_mul_right b le, Nat.mul_le_mul_right a le,
          Nat.mul_le_mul_left (a - b) le]
    have bound : (a + b) ^ 3 ≤ 2020 * ((a + b) ^ 2 + 16) := by
      linarith [Nat.mul_le_mul_left (3 * (a + b) + 2020) amgm]
    have small : a + b < 3030 := by
      by_contra! big
      linarith [Nat.mul_le_mul_right ((a + b) ^ 2) big, Nat.pow_le_pow_left big 2]
    have cases : a + b = 1010 ∨ a + b = 2020 := by omega
    rcases cases with e | e
    · rw [e] at eq
      omega
    · rw [e] at eq
      have prod : a * b = 1010 ^ 2 - 1 := by omega
      have roots : (a : ℤ) = 1009 ∨ (a : ℤ) = 1011 := by
        have sumZ : (a : ℤ) + b = 2020 := by omega
        have prodZ : (a : ℤ) * b = 1020099 := by exact_mod_cast prod
        have poly : ((a : ℤ) - 1009) * (a - 1011) = 0 := by
          linarith [congrArg (fun z : ℤ => a * z) sumZ]
        simpa only [mul_eq_zero, sub_eq_zero] using poly
      omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

end Bariz.Turkey.TST2020.P1
