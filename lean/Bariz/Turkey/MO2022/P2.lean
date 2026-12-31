module

public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Turkey Mathematical Olympiad 2022, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2983569p26754351)

## Restatement

Let $k,n$ be positive integers with $k\ge n!$.
Prove that $\varphi(k)\ge(n-1)!$, where $\varphi$ is Euler’s totient function.

## Solution

Let $p_1<\cdots<p_r$ be the distinct prime divisors of $k$.
Clearly $p_i\ge i+1$. If $r\ge n-1$, we have
$$
\varphi(k)=\frac{k}{p_1\cdots p_r}\prod_{i=1}^r(p_i-1)
\ge\prod_{i=1}^r i=r!\ge(n-1)!.
$$
On the other hand,
$$
\frac{k}{\varphi(k)}
=\prod_{i=1}^r\frac{p_i}{p_i-1}
\le\prod_{i=1}^r\frac{i+1}{i}=r+1.
$$
Thus for $r<n-1$, we have $n\varphi(k)\ge k\ge n!$, as desired. $\square$
-/

namespace Bariz.Turkey.MO2022.P2

open Finset Nat

/-- Insert the factors in increasing order, keeping both product estimates. -/
private lemma estimates (s : Finset ℕ) (h : ∀ p ∈ s, 2 ≤ p) :
    s.card.factorial ≤ ∏ p ∈ s, (p - 1) ∧
    ∏ p ∈ s, p ≤ (s.card + 1) * ∏ p ∈ s, (p - 1) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert p s lt ih =>
    have fresh : p ∉ s := fun hp => (lt p hp).false
    have hp := h p (mem_insert_self _ _)
    have hs : ∀ q ∈ s, 2 ≤ q := fun q hq => h q (mem_insert_of_mem hq)
    have size : s.card + 1 ≤ p - 1 := by
      have sub : s ⊆ Ico 2 p := fun q hq => mem_Ico.mpr ⟨hs q hq, lt q hq⟩
      have := card_le_card sub
      rw [Nat.card_Ico] at this
      omega
    obtain ⟨lower, upper⟩ := ih hs
    rw [card_insert_of_notMem fresh, prod_insert fresh, prod_insert fresh, factorial_succ]
    refine ⟨Nat.mul_le_mul size lower, ?_⟩
    calc
      _ ≤ p * ((s.card + 1) * ∏ q ∈ s, (q - 1)) := Nat.mul_le_mul_left p upper
      _ ≤ _ := by
        rw [← mul_assoc, ← mul_assoc]
        exact Nat.mul_le_mul_right _ (by nlinarith [Nat.sub_add_cancel (show 1 ≤ p by omega)])

public theorem solution {k n : ℕ} (hn : 0 < n) (hk : n.factorial ≤ k) :
    (n - 1).factorial ≤ k.totient := by
  have pos := (factorial_pos n).trans_le hk
  obtain ⟨lower, upper⟩ :=
    estimates k.primeFactors fun _ h => (prime_of_mem_primeFactors h).two_le
  have dvd := prod_primeFactors_dvd k
  have prodpos := Nat.pos_of_dvd_of_pos dvd pos
  rcases le_total (n - 1) k.primeFactors.card with large | small
  · rw [totient_eq_div_primeFactors_mul]
    exact (factorial_le large).trans (lower.trans
      (Nat.le_mul_of_pos_left _ (Nat.div_pos (Nat.le_of_dvd pos dvd) prodpos)))
  · apply Nat.le_of_mul_le_mul_left _ hn
    have fac : n * (n - 1).factorial = n.factorial := by
      conv => rhs; rw [← Nat.sub_add_cancel hn, factorial_succ, Nat.sub_add_cancel hn]
    rw [fac]
    apply hk.trans
    rw [totient_eq_div_primeFactors_mul]
    calc
      k = (k / ∏ p ∈ k.primeFactors, p) * ∏ p ∈ k.primeFactors, p :=
        (Nat.div_mul_cancel dvd).symm
      _ ≤ (k / ∏ p ∈ k.primeFactors, p) * (n * ∏ p ∈ k.primeFactors, (p - 1)) :=
        Nat.mul_le_mul_left _ (upper.trans (Nat.mul_le_mul_right _ (by omega)))
      _ = _ := by ring

end Bariz.Turkey.MO2022.P2
