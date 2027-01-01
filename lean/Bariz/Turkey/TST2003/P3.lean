module

public import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2003, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h528533p3007203)

## Restatement

Can a strictly increasing arithmetic progression consist entirely of
perfect powers of natural numbers with exponents greater than one

(a) if it has $2003$ terms,

(b) if it has infinitely many terms?

## Solution

(a) Yes, and any finite length works. We construct a progression
$a,2a,\ldots,na$ of perfect powers. Start with $1=1^2$. Suppose we have
$n$ terms and let $k$ be a common multiple of their exponents.
Put $z=(n+1)a$ and multiply all terms by $z^k$. Each remains a perfect
power with its original exponent, and the next term is $z^{k+1}$.

(b) No. Let the progression be $a+dn$ with $d>0$. Choose a prime $p>d$.
For some $n\ge0$ we have $p\mid a+dn$, since $d$ is invertible modulo $p$.
Then $a+d(n+p)$ is also divisible by $p$. If both terms were perfect
powers, both would be divisible by $p^2$, forcing $p^2\mid dp$.
This is impossible. $\square$
-/

namespace Bariz.Turkey.TST2003.P3

public def PerfectPower (m : ℕ) : Prop := ∃ b e : ℕ, 1 < e ∧ m = b ^ e

-- Record a common multiple of the exponents along with the progression.
private lemma finite_aux (n : ℕ) :
    ∃ a k : ℕ, 0 < a ∧ 0 < k ∧
    ∀ i < n, ∃ b e : ℕ, 1 < e ∧ e ∣ k ∧ a * (i + 1) = b ^ e := by
  induction n with
  | zero => exact ⟨1, 1, by decide, by decide, fun i hi ↦ by omega⟩
  | succ n ih =>
    obtain ⟨a, k, ha, hk, h⟩ := ih
    let z := a * (n + 1)
    have hz : 0 < z := Nat.mul_pos ha (Nat.succ_pos _)
    refine ⟨a * z ^ k, k * (k + 1), Nat.mul_pos ha (pow_pos hz k),
      Nat.mul_pos hk (Nat.succ_pos _), ?_⟩
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | rfl
    · obtain ⟨b, e, he, hd, eq⟩ := h i lt
      obtain ⟨t, ht⟩ := hd
      refine ⟨b * z ^ t, e, he, dvd_trans ⟨t, ht⟩ (dvd_mul_right _ _), ?_⟩
      rw [mul_pow b, ← pow_mul, mul_comm t e, ← ht, ← eq]
      ring
    · exact ⟨z, k + 1, by omega, dvd_mul_left _ _, by rw [pow_succ]; unfold z; ring⟩

public theorem finite_length (n : ℕ) :
    ∃ a d : ℕ, 0 < d ∧ ∀ i < n, PerfectPower (a + d * i) := by
  obtain ⟨a, _, ha, _, h⟩ := finite_aux n
  refine ⟨a, a, ha, fun i hi ↦ ?_⟩
  obtain ⟨b, e, he, _, eq⟩ := h i hi
  exact ⟨b, e, he, by rw [← eq]; ring⟩

private lemma twice {x p : ℕ} (hp : p.Prime) (hx : PerfectPower x) (h : p ∣ x) :
    p * p ∣ x := by
  obtain ⟨b, e, he, rfl⟩ := hx
  rw [← sq]
  exact (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow h) 2).trans (pow_dvd_pow _ he)

public theorem solution :
    (∃ a d : ℕ, 0 < d ∧ ∀ i < 2003, PerfectPower (a + d * i)) ∧
    ¬ (∃ a d : ℕ, 0 < d ∧ ∀ i, PerfectPower (a + d * i)) := by
  refine ⟨finite_length _, ?_⟩
  rintro ⟨a, d, hd, h⟩
  obtain ⟨p, hpd, hp⟩ := Nat.exists_infinite_primes (d + 1)
  have : Fact p.Prime := ⟨hp⟩
  have nz : (d : ZMod p) ≠ 0 := fun e ↦
    (not_le.mpr hpd) (Nat.le_of_dvd hd ((ZMod.natCast_eq_zero_iff _ _).mp e))
  let n := (-(a : ZMod p) / d).val
  have hn : p ∣ a + d * n := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_mul]
    unfold n
    rw [ZMod.natCast_zmod_val, mul_div_cancel₀ _ nz, add_neg_cancel]
  have hn' : p ∣ a + d * (n + p) := by
    rw [mul_add, ← add_assoc]
    exact dvd_add hn (dvd_mul_left _ _)
  have h₂ := twice hp (h (n + p)) hn'
  rw [mul_add, ← add_assoc] at h₂
  have div : p * p ∣ d * p := (Nat.dvd_add_right (twice hp (h n) hn)).mp h₂
  exact (not_le.mpr hpd) (Nat.le_of_dvd hd (Nat.dvd_of_mul_dvd_mul_right hp.pos div))

end Bariz.Turkey.TST2003.P3
