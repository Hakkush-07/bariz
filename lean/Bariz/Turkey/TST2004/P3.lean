module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Carmichael
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2004, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h490131p2748273)

## Restatement

Let $n$ be a positive integer. Determine all integers $r$ with
$n+1\le r\le3n+2$ having the following property. For every positive
integer $m$ and integers $a_1,\ldots,a_m,b_1,\ldots,b_m$, if
$$
\sum_{i=1}^m a_i b_i^k=0\qquad(1\le k\le n),
$$
then $r\mid\sum_{i=1}^m a_i b_i^r$.

## Solution

All values in the given range work except $(n,r)=(1,4),(2,8)$.

Write $S_k=\sum a_i b_i^k$. We show $p^e\mid S_r$ for each prime power
$p^e\mid r$. For odd $p$, take $k=r/p$. Then $p^{e-1}\le k\le n$, so
$k\ge e$, and $r-k$ is a multiple of $\varphi(p^e)$. Thus
$$b^r\equiv b^k\pmod{p^e}$$
by Euler's theorem when $p\nmid b$, and both sides vanish otherwise.
Consequently $S_r\equiv S_k=0$.

For $p=2$ the same argument works with $k=1$ modulo $2$ and $k=2$
modulo $4$ whenever $k\le n$. For $e\ge4$ take $k=2^{e-2}$, so
$e\le k\le r/4\le n$. Every odd $b$ satisfies $b^k\equiv1\pmod{2^e}$,
by repeatedly squaring $b^2\equiv1\pmod8$. Again $S_r\equiv S_k$.

For $8\mid r$ we have
$$
b^r\equiv b^8\equiv b^2+2(b^3-b)\pmod8
$$
by checking the eight residues. This suffices for $n\ge3$.

It remains to rule out the two exceptions. For $n=1$ take
$S_k=2^k-2$, so $S_1=0$ but $4\nmid S_4$. For $n=2$ take
$S_k=3^k-3\cdot2^k+3$. Then $S_1=S_2=0$ but $8\nmid S_8$. $\square$
-/

namespace Bariz.Turkey.TST2004.P3

open Finset ArithmeticFunction

public def Works (n r : ℕ) : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ a b : Fin m → ℤ,
    (∀ k : ℕ, 1 ≤ k → k ≤ n → ∑ i, a i * b i ^ k = 0) →
      (r : ℤ) ∣ ∑ i, a i * b i ^ r

-- Reduce the exponent on units. On nonunits both powers vanish.
private lemma reduce {p e r k : ℕ} (hp : p.Prime) (hk : e ≤ k) (hkr : k ≤ r)
    (period : carmichael (p ^ e) ∣ r - k) (x : ZMod (p ^ e)) : x ^ r = x ^ k := by
  have : NeZero p := ⟨hp.ne_zero⟩
  by_cases h : p ∣ x.val
  · have z : x ^ e = 0 := by
      rw [← ZMod.natCast_zmod_val x, ← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
      exact pow_dvd_pow_of_dvd h e
    have zero (j : ℕ) (hj : e ≤ j) : x ^ j = 0 := by
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hj
      rw [pow_add, z, zero_mul]
    rw [zero r (hk.trans hkr), zero k hk]
  · have u : IsUnit x := by
      rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime]
      exact (hp.coprime_iff_not_dvd.mpr h).symm.pow_right e
    have h₁ := congrArg Units.val (pow_carmichael u.unit)
    rw [Units.val_pow_eq_pow_val, u.unit_spec, Units.val_one] at h₁
    obtain ⟨t, ht⟩ := period
    conv => lhs; rw [← Nat.add_sub_of_le hkr, pow_add, ht, pow_mul, h₁, one_pow, mul_one]

private lemma odd_prime {p r n : ℕ} (hp : p.Prime) (ne : p ≠ 2)
    (hr : 0 < r) (upper : r ≤ 3 * n + 2) (e : ℕ) (hd : p ^ (e + 1) ∣ r) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ ∀ x : ZMod (p ^ (e + 1)), x ^ r = x ^ k := by
  obtain ⟨t, ht⟩ := hd
  let k := p ^ e * t
  have eq : r = p * k := by rw [ht, pow_succ]; unfold k; ring
  have kp : 0 < k := Nat.pos_of_ne_zero (by intro h; rw [h, mul_zero] at eq; omega)
  have lower : e + 1 ≤ k := by
    have le : e < p ^ e := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp.two_le e)
    exact le.trans_le (Nat.le_of_dvd kp ⟨t, rfl⟩)
  have h₃ : 3 ≤ p := by have := hp.two_le; omega
  have lt := Nat.mul_le_mul_right k h₃
  refine ⟨k, kp, by omega, reduce hp lower (by omega) ?_⟩
  rw [carmichael_pow_of_prime_ne_two _ hp ne, Nat.totient_prime_pow hp (Nat.succ_pos _),
    Nat.succ_sub_one, eq, ← Nat.sub_one_mul]
  exact ⟨t, by unfold k; ring⟩

private lemma two_bound (d : ℕ) : d + 4 ≤ 2 ^ (d + 2) := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [pow_succ]
    omega

private lemma two_prime {r n : ℕ} (hn : 0 < n) (hr : 0 < r) (upper : r ≤ 3 * n + 2)
    (except : ¬ (n = 1 ∧ r = 4))
    (e : ℕ) (he : 0 < e) (not_three : e ≠ 3) (hd : 2 ^ e ∣ r) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ ∀ x : ZMod (2 ^ e), x ^ r = x ^ k := by
  have le := Nat.le_of_dvd hr hd
  have small (k : ℕ) (lo : e ≤ k) (hi : k ≤ n) (hk : k ∣ 2 ^ e)
      (hk' : carmichael (2 ^ e) = k) :
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ ∀ x : ZMod (2 ^ e), x ^ r = x ^ k := by
    refine ⟨k, by omega, hi, reduce Nat.prime_two lo (Nat.le_of_dvd hr (hk.trans hd)) ?_⟩
    rw [hk']
    exact Nat.dvd_sub (hk.trans hd) (dvd_refl k)
  rcases (show e = 1 ∨ e = 2 ∨ 4 ≤ e by omega) with rfl | rfl | h
  · exact small 1 le_rfl hn (by decide) (by rw [carmichael_two_pow_of_le_two (by decide)]; decide)
  · change 4 ∣ r at hd
    exact small 2 le_rfl (by omega) (by decide)
      (by rw [carmichael_two_pow_of_le_two (by decide)]; decide)
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have eq : 2 ^ (4 + d) = 2 ^ (d + 2) * 4 := by rw [show 4 + d = d + 2 + 2 by omega, pow_add]; rfl
    rw [eq] at le
    apply small (2 ^ (d + 2)) (by simpa [add_comm] using two_bound d) (by omega)
    · rw [eq]
      exact dvd_mul_right _ _
    · rw [carmichael_two_pow_of_ne_two (by omega), show 4 + d - 2 = d + 2 by omega]


private lemma eight {r : ℕ} (hr : 0 < r) (hd : 8 ∣ r) (x : ZMod 8) :
    x ^ r = x ^ 2 + 2 * (x ^ 3 - x ^ 1) := by
  have period : carmichael (2 ^ 3) ∣ r - 8 := by
    rw [carmichael_two_pow_of_ne_two (by decide)]
    exact Nat.dvd_sub (dvd_trans (by decide : 2 ^ (3 - 2) ∣ 8) hd) (by decide)
  have e := reduce Nat.prime_two (by decide : 3 ≤ 8) (Nat.le_of_dvd hr hd) period x
  exact e.trans ((by decide +kernel : ∀ z : ZMod 8,
    z ^ 8 = z ^ 2 + 2 * (z ^ 3 - z ^ 1)) x)

private lemma sufficient {n r : ℕ} (hn : 0 < n) (lo : n + 1 ≤ r)
    (hi : r ≤ 3 * n + 2) (a₁ : ¬ (n = 1 ∧ r = 4)) (a₂ : ¬ (n = 2 ∧ r = 8)) :
    Works n r := by
  intro m _ a b h
  have hr : 0 < r := by omega
  rw [Int.natCast_dvd, Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e hp hd
  by_cases z : e = 0
  · rw [z, pow_zero]; exact one_dvd _
  rw [← Int.natCast_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  have sum (N k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ n) :
      ∑ i, (a i : ZMod N) * (b i : ZMod N) ^ k = 0 := by
    simpa using congrArg (Int.cast : ℤ → ZMod N) (h k hk hk')
  have apply_pow (red : ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ ∀ x : ZMod (p ^ e), x ^ r = x ^ k) :
      ∑ i, (a i : ZMod (p ^ e)) * (b i : ZMod (p ^ e)) ^ r = 0 := by
    obtain ⟨k, hk, hn', rule⟩ := red
    simp_rw [rule]
    exact sum _ _ hk hn'
  by_cases h₂ : p = 2
  · subst p
    by_cases h₃ : e = 3
    · subst e
      change 8 ∣ r at hd
      have hn₃ : 3 ≤ n := by omega
      change ∑ i, (a i : ZMod 8) * (b i : ZMod 8) ^ r = 0
      simp_rw [eight hr hd, mul_add, ← mul_assoc, mul_comm _ (2 : ZMod 8), mul_assoc,
        mul_sub]
      rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, sum 8 2 (by decide) (by omega),
        sum 8 3 (by decide) hn₃, sum 8 1 le_rfl hn]
      simp
    exact apply_pow (two_prime hn hr hi a₁ e (by omega) h₃ hd)
  · apply apply_pow
    cases e with
    | zero => contradiction
    | succ e => exact odd_prime hp h₂ hr hi e hd

private lemma first : ¬ Works 1 4 := by
  intro h
  let a : Fin 2 → ℤ := fun i ↦ if i = 0 then 1 else -2
  let b : Fin 2 → ℤ := fun i ↦ if i = 0 then 2 else 1
  have h₀ := h 2 (by decide) a b (by
    intro k lo hi
    rw [show k = 1 by omega, Fin.sum_univ_two]
    decide +kernel)
  rw [Fin.sum_univ_two] at h₀
  revert h₀
  decide +kernel

private lemma second : ¬ Works 2 8 := by
  intro h
  let a : Fin 3 → ℤ := fun i ↦ if i = 0 then 1 else if i = 1 then -3 else 3
  let b : Fin 3 → ℤ := fun i ↦ 3 - i.val
  have h₀ := h 3 (by decide) a b (by
    intro k lo hi
    rw [Fin.sum_univ_three]
    interval_cases k <;> decide +kernel)
  rw [Fin.sum_univ_three] at h₀
  revert h₀
  decide +kernel

public theorem solution {n r : ℕ} (hn : 0 < n) (lo : n + 1 ≤ r) (hi : r ≤ 3 * n + 2) :
    Works n r ↔ ¬ (n = 1 ∧ r = 4) ∧ ¬ (n = 2 ∧ r = 8) := by
  constructor
  · intro h
    constructor
    · rintro ⟨rfl, rfl⟩
      exact first h
    · rintro ⟨rfl, rfl⟩
      exact second h
  · exact fun h ↦ sufficient hn lo hi h.1 h.2

end Bariz.Turkey.TST2004.P3
