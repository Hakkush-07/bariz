module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity

/-!
# Turkey Junior Mathematical Olympiad 2011, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h487006p2728813)

## Restatement

For positive integers $m<n$, put
$$
p=\frac{n^2+m^2}{\sqrt{n^2-m^2}}.
$$
(a) Find three pairs $(m,n)$ for which $p$ is prime.

(b) Prove that every such prime satisfies $p\equiv1\pmod8$.

## Solution

(a) The pairs $(6,10),(12,15),(60,68)$ give $17,41,257$, respectively.

(b) Put $k=\sqrt{n^2-m^2}$. As $k=(n^2+m^2)/p$ is rational and its
square is an integer, $k$ is an integer. Also $0<k<n<p$, since
$pk=n^2+m^2>n^2$. Now
$$
(n+m)^4+k^4=(n+m)^2\big((n+m)^2+(n-m)^2\big)
=2(n+m)^2(n^2+m^2).
$$
Hence $u=(n+m)/k$ taken modulo $p$ satisfies $u^4\equiv-1\pmod p$.
Since $p>2$, the order of $u$ is exactly $8$, so $8\mid p-1$. $\square$
-/

namespace Bariz.Turkey.JMO2011.P3

@[expose] public noncomputable def value (m n : ℕ) : ℝ :=
  ((n : ℝ) ^ 2 + (m : ℝ) ^ 2) / Real.sqrt ((n : ℝ) ^ 2 - (m : ℝ) ^ 2)

private lemma denominator {m n p : ℕ} (hmn : m < n)
    (hp : p.Prime) (he : value m n = p) :
    ∃ k : ℕ, k ^ 2 + m ^ 2 = n ^ 2 ∧ n ^ 2 + m ^ 2 = p * k := by
  have hd : 0 < (n : ℝ) ^ 2 - (m : ℝ) ^ 2 := by
    exact sub_pos.mpr (by exact_mod_cast Nat.pow_lt_pow_left hmn (by decide : 2 ≠ 0))
  unfold value at he
  rw [div_eq_iff (Real.sqrt_pos.2 hd).ne'] at he
  have h : (n ^ 2 + m ^ 2) ^ 2 = p ^ 2 * (n ^ 2 - m ^ 2) := by
    have ht := congrArg (· ^ 2) he
    rw [mul_pow, Real.sq_sqrt hd.le] at ht
    have hle := Nat.pow_le_pow_left hmn.le 2
    exact_mod_cast ht
  obtain ⟨k, hk⟩ := hp.dvd_of_dvd_pow
    (show p ∣ (n ^ 2 + m ^ 2) ^ 2 by rw [h, sq p]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  rw [hk, mul_pow] at h
  have eq := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) h
  have hle := Nat.pow_le_pow_left hmn.le 2
  exact ⟨k, by omega, hk⟩

private lemma orderEight {p : ℕ} [Fact p.Prime] (h2 : 2 < p) (u : ZMod p)
    (he : u ^ 4 = -1) : p % 8 = 1 := by
  have hn : (-1 : ZMod p) ≠ 1 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by
      push_cast
      rw [← one_add_one_eq_two]
      simpa using congrArg (fun t : ZMod p => t + 1) h.symm)
    exact h2.not_ge (Nat.le_of_dvd (by decide) hd)
  have ho : orderOf u = 8 := by
    apply orderOf_eq_prime_pow (p := 2) (n := 2)
    · exact fun h => hn (he.symm.trans h)
    · change u ^ (4 * 2) = 1
      rw [pow_mul, he]
      norm_num
  have hu : u ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by decide)] at he
    exact neg_ne_zero.mpr one_ne_zero he.symm
  have hd := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hu)
  rw [ho] at hd
  omega

private lemma congruence {m n p : ℕ} (hm : 0 < m) (hmn : m < n)
    (hp : p.Prime) (he : value m n = p) : p % 8 = 1 := by
  obtain ⟨k, hk, hs⟩ := denominator hmn hp he
  have hk0 : 0 < k := by nlinarith
  have hkn : k < n := by nlinarith
  have hnp : n < p := by nlinarith
  have : Fact p.Prime := ⟨hp⟩
  have hne : (k : ZMod p) ≠ 0 :=
    fun h => (hkn.trans hnp).not_ge (Nat.le_of_dvd hk0 ((ZMod.natCast_eq_zero_iff k p).mp h))
  have hd : p ∣ (n + m) ^ 4 + k ^ 4 := by
    have id : (n + m) ^ 4 + k ^ 4 = 2 * (n + m) ^ 2 * (n ^ 2 + m ^ 2) := by
      have ht := congrArg (· ^ 2) hk
      nlinarith only [ht, congrArg (· * m ^ 2) hk]
    rw [id, hs]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have hz := (ZMod.natCast_eq_zero_iff _ p).mpr hd
  push_cast at hz
  apply orderEight (by omega) (((n : ZMod p) + (m : ZMod p)) / (k : ZMod p))
  rw [div_pow, div_eq_iff (pow_ne_zero _ hne), neg_one_mul]
  exact eq_neg_of_add_eq_zero_left hz

public theorem solution :
    (value 6 10 = 17 ∧ Nat.Prime 17) ∧
    (value 12 15 = 41 ∧ Nat.Prime 41) ∧
    (value 60 68 = 257 ∧ Nat.Prime 257) ∧
    ∀ m n p : ℕ, 0 < m → m < n → p.Prime → value m n = p → p % 8 = 1 := by
  refine ⟨⟨?_, by norm_num⟩, ⟨?_, by norm_num⟩, ⟨?_, by norm_num⟩,
    fun _ _ _ => congruence⟩
  · have h : Real.sqrt 64 = 8 :=
      (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
    norm_num [value, h]
  · have h : Real.sqrt 81 = 9 :=
      (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
    norm_num [value, h]
  · have h : Real.sqrt 1024 = 32 :=
      (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
    norm_num [value, h]

end Bariz.Turkey.JMO2011.P3
