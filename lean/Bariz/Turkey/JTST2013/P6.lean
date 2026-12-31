module

public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.NumberTheory.Wilson
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.LinearCombination

/-!
# Turkey JBMO Team Selection Test 2013, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h536626p3082205)

## Restatement

Find all positive integers $n$ such that $2n+7\mid n!-1$.

## Solution

**Answer.** $1,5,8$.

Checking $n\le3$ gives only $1$. For $n\ge4$, put $p=2n+7$. If $p$ were
composite, it would have a prime divisor at most $\sqrt p\le n$. This
divisor would divide both $n!$ and $n!-1$, a contradiction.

Working modulo $p$, pair the factors of $(p-1)!$ from opposite ends.
Wilson's theorem gives
$$
-1\equiv (p-1)!\equiv(-1)^{n+3}((n+3)!)^2.
$$
But $n!\equiv1$, so
$$
8(n+3)!\equiv(2n+2)(2n+4)(2n+6)\equiv(-5)(-3)(-1)=-15.
$$
Squaring gives $225\equiv64(-1)^n$. Hence $p$ divides either
$161=7\cdot23$ or $289=17^2$. Thus $p=23$ or $17$, giving $n=8$ or $5$.
Both work. $\square$
-/

namespace Bariz.Turkey.JTST2013.P6

private lemma prime {n p : ℕ} (hn : 4 ≤ n) (e : p = 2 * n + 7)
    (h : p ∣ n.factorial - 1) : p.Prime := by
  by_contra np
  have hq := Nat.minFac_prime (show p ≠ 1 by omega)
  have sq := Nat.minFac_sq_le_self (by omega) np
  have le : p.minFac ≤ n := by by_contra! gt; nlinarith
  have d := Nat.dvd_factorial hq.pos le
  have d' := (Nat.minFac_dvd p).trans h
  have both : p.minFac ∣ 1 := by
    have := Nat.factorial_pos n
    simpa [Nat.sub_sub_self this] using Nat.dvd_sub d d'
  exact hq.ne_one (Nat.eq_one_of_dvd_one both)

private lemma wilson {n p : ℕ} (hp : p.Prime) (e : p = 2 * n + 7) :
    (-1 : ZMod p) ^ (n + 3) * ((n + 3).factorial : ZMod p) ^ 2 = -1 := by
  have : Fact p.Prime := ⟨hp⟩
  have odd : Odd p := Nat.odd_iff.mpr (by omega)
  have fac := ZMod.wilsons_lemma p
  rw [ZMod.factorial_eq_neg_one_pow_mul_half_factorial_sq odd,
    show (p - 1) / 2 = n + 3 by omega] at fac
  exact fac

private lemma middle {n p : ℕ} (e : p = 2 * n + 7) (h : p ∣ n.factorial - 1) :
    8 * ((n + 3).factorial : ZMod p) = -15 := by
  have a : (n.factorial : ZMod p) = 1 := by
    simpa using ((ZMod.natCast_eq_natCast_iff 1 n.factorial p).mpr
      ((Nat.modEq_iff_dvd' (Nat.factorial_pos n)).mpr h)).symm
  have z : 2 * (n : ZMod p) + 7 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff (2 * n + 7) p).mpr (by rw [← e])
  have a₁ : 2 * ((n : ZMod p) + 1) = -5 := by linear_combination z
  have a₂ : 2 * ((n : ZMod p) + 2) = -3 := by linear_combination z
  have a₃ : 2 * ((n : ZMod p) + 3) = -1 := by linear_combination z
  rw [Nat.factorial_succ (n + 2), Nat.factorial_succ (n + 1), Nat.factorial_succ n]
  push_cast
  rw [a]
  linear_combination (2 * (n + 2) * (2 * (n + 3))) * a₁ -
    5 * (2 * (n + 3)) * a₂ + 15 * a₃

public theorem solution (n : ℕ) (hn : 0 < n) :
    2 * n + 7 ∣ n.factorial - 1 ↔ n = 1 ∨ n = 5 ∨ n = 8 := by
  constructor
  · intro h
    by_cases small : n ≤ 3
    · have : n = 1 ∨ n = 2 ∨ n = 3 := by omega
      rcases this with rfl | rfl | rfl
      · exact .inl rfl
      · exact (by decide : ¬11 ∣ (2 : ℕ).factorial - 1) h |>.elim
      · exact (by decide : ¬13 ∣ (3 : ℕ).factorial - 1) h |>.elim
    let p := 2 * n + 7
    have hp : p.Prime := prime (by omega : 4 ≤ n) rfl h
    have w := wilson hp (show p = 2 * n + 7 from rfl)
    have f := congrArg (fun x : ZMod p => x ^ 2) (middle (show p = 2 * n + 7 from rfl) h)
    change (8 * ((n + 3).factorial : ZMod p)) ^ 2 = (-15) ^ 2 at f
    have div : p ∣ 7 * 23 ∨ p ∣ 17 ^ 2 := by
      rcases Nat.even_or_odd (n + 3) with he | ho
      · right
        rw [he.neg_one_pow] at w
        apply (ZMod.natCast_eq_zero_iff _ _).mp
        push_cast
        linear_combination 64 * w - f
      · left
        rw [ho.neg_one_pow] at w
        apply (ZMod.natCast_eq_zero_iff _ _).mp
        push_cast
        linear_combination -64 * w - f
    have e : p = 2 * n + 7 := rfl
    rcases div with d | d
    · rcases hp.dvd_mul.mp d with a | a
      · have := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp a
        omega
      · have := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp a
        omega
    · have := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (hp.dvd_of_dvd_pow d)
      omega
  · rintro (rfl | rfl | rfl) <;> decide

end Bariz.Turkey.JTST2013.P6
