module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.Monotone.Defs

import Mathlib.Analysis.MeanInequalities
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Positivity

/-!
# Turkey Junior Mathematical Olympiad 2025, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3734792p36720229)

## Restatement

Let $1\le a_1\le a_2\le\cdots\le a_{16}\le 33$ be real numbers. Find the minimum of
$$
P=\frac{a_1}{a_2}+\frac{a_3}{a_4}+\cdots+\frac{a_{15}}{a_{16}}.
$$

## Solution

**Answer.** $\dfrac{8}{\sqrt[8]{33}}$.

Consider $n$ pairs with upper bound $U\ge 1$. Rearranging the factors gives
$$
\prod_{i=1}^n \frac{a_{2i-1}}{a_{2i}}
=\frac{a_1}{a_{2n}}\prod_{i=1}^{n-1}\frac{a_{2i+1}}{a_{2i}}
\ge \frac1U.
$$
By AM–GM the sum of the ratios is at least $n/U^{1/n}$.

For equality take $q=U^{1/n}$ and use $(q^{i-1},q^i)$ for pair $i$.
The list is nondecreasing, starts at $1$ and ends at $U$. All ratios are $1/q$.
For $n=8$ and $U=33$ the minimum is $8/\sqrt[8]{33}$. $\square$
-/

namespace Bariz.Turkey.JMO2025.P2

variable {n : ℕ} {U : ℝ}

/-- Lean starts indexing at zero. Pair i consists of the entries at 2i and 2i+1. -/
@[expose] public noncomputable def ratio (a : Fin (2 * n) → ℝ) (i : Fin n) : ℝ :=
  a ⟨2 * i.val, by omega⟩ / a ⟨2 * i.val + 1, by omega⟩

@[expose] public def Values (n : ℕ) (U : ℝ) : Set ℝ :=
  {p | ∃ a : Fin (2 * n) → ℝ, Monotone a ∧ (∀ i, 1 ≤ a i) ∧
    (∀ i, a i ≤ U) ∧ ∑ i, ratio a i = p}

/-- Each denominator except the last is at most the next numerator.
The first numerator is at least 1, and the last denominator is at most U. -/
lemma product_bound (hn : 0 < n) (hu : 1 ≤ U) (a : Fin (2 * n) → ℝ)
    (mono : Monotone a) (lo : ∀ i, 1 ≤ a i) (hi : ∀ i, a i ≤ U) :
    1 / U ≤ ∏ i, ratio a i := by
  cases n with
  | zero => exact (lt_irrefl _ hn).elim
  | succ k =>
    let b (i : Fin (k + 1)) := a ⟨2 * i.val, by omega⟩
    let c (i : Fin (k + 1)) := a ⟨2 * i.val + 1, by omega⟩
    have pos (i) : 0 < a i := lt_of_lt_of_le zero_lt_one (lo i)
    have chain : (∏ i : Fin k, c i.castSucc) ≤ ∏ i : Fin k, b i.succ := by
      apply Finset.prod_le_prod₀ (fun i _ => (pos _).le)
      intro i _
      apply mono
      simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ]
      omega
    have last : 0 < ∏ i, c i := Finset.prod_pos fun _ _ => pos _
    change 1 / U ≤ ∏ i, b i / c i
    rw [Finset.prod_div_distrib, div_le_div_iff₀ (lt_of_lt_of_le zero_lt_one hu) last,
      Fin.prod_univ_castSucc c, Fin.prod_univ_succ b, one_mul]
    have nonneg : 0 ≤ ∏ i : Fin k, b i.succ := Finset.prod_nonneg fun _ _ => (pos _).le
    apply mul_le_mul _ (hi _) (pos _).le (mul_nonneg (pos _).le nonneg)
    exact chain.trans (le_mul_of_one_le_left nonneg (lo _))

lemma lower_bound (hn : 0 < n) (hu : 1 ≤ U) (a : Fin (2 * n) → ℝ)
    (mono : Monotone a) (lo : ∀ i, 1 ≤ a i) (hi : ∀ i, a i ≤ U) :
    (n : ℝ) / U ^ (n : ℝ)⁻¹ ≤ ∑ i, ratio a i := by
  have pos : 0 < (n : ℝ) := by positivity
  have posU := lt_of_lt_of_le zero_lt_one hu
  have nn (i : Fin n) : 0 ≤ ratio a i :=
    div_nonneg (zero_le_one.trans (lo _)) (zero_le_one.trans (lo _))
  have mean := Real.geom_mean_le_arith_mean Finset.univ (fun _ => 1) (ratio a)
    (by simp) (by simpa using pos) (fun i _ => nn i)
  simp only [Real.rpow_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, one_mul] at mean
  have h := (Real.rpow_le_rpow (by positivity) (product_bound hn hu a mono lo hi)
    (inv_nonneg.mpr pos.le)).trans mean
  rw [one_div, Real.inv_rpow posU.le, le_div_iff₀ pos, mul_comm, ← div_eq_mul_inv] at h
  exact h

/-- For q the nth root of U, take 1, q, q, q², q², ..., qⁿ.
Every ratio is 1/q. -/
lemma attain (hn : 0 < n) (hu : 1 ≤ U) : (n : ℝ) / U ^ (n : ℝ)⁻¹ ∈ Values n U := by
  let q := U ^ (n : ℝ)⁻¹
  have hq : 1 ≤ q := Real.one_le_rpow hu (by positivity)
  have pos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have last : q ^ n = U := Real.rpow_inv_natCast_pow (zero_le_one.trans hu) hn.ne'
  let a (i : Fin (2 * n)) := q ^ ((i.val + 1) / 2)
  refine ⟨a, ?_, ?_, ?_, ?_⟩
  · intro i j h
    exact pow_le_pow_right₀ hq (by omega)
  · exact fun _ => one_le_pow₀ hq
  · intro i
    exact (pow_le_pow_right₀ hq (show (i.val + 1) / 2 ≤ n by omega)).trans_eq last
  · have eq (i : Fin n) : ratio a i = 1 / q := by
      simp only [ratio, a]
      rw [show (2 * i.val + 1) / 2 = i.val by omega,
        show (2 * i.val + 1 + 1) / 2 = i.val + 1 by omega, pow_succ,
        div_mul_eq_div_div, div_self (pow_ne_zero _ pos.ne')]
    simp [eq, q, div_eq_mul_inv]

/-- The minimum with n pairs and upper endpoint U. -/
public theorem minimum (hn : 0 < n) (hu : 1 ≤ U) :
    IsLeast (Values n U) ((n : ℝ) / U ^ (n : ℝ)⁻¹) := by
  refine ⟨attain hn hu, ?_⟩
  rintro _ ⟨a, mono, lo, hi, rfl⟩
  exact lower_bound hn hu a mono lo hi

public theorem solution : IsLeast (Values 8 33) (8 / 33 ^ (1 / 8 : ℝ)) := by
  simpa using minimum (n := 8) (U := 33) (by decide) (by norm_num)

end Bariz.Turkey.JMO2025.P2
