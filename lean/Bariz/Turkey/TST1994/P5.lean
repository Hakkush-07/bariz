module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Turkey Team Selection Test 1994, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h396463p2204691)

## Restatement

Show that there are sequences of positive integers $(n_i)$ and $(m_i)$
such that
$$
\lim_{i\to\infty}\frac{2^{n_i}}{3^{m_i}}=1.
$$

## Solution

Set $\alpha=\log 3/\log 2>1$. For every positive integer $i$,
Dirichlet's approximation theorem gives integers $m_i,n_i$ with
$$
1\le m_i\le i,\qquad |m_i\alpha-n_i|\le\frac1{i+1}.
$$
Indeed, among the $i+1$ fractional parts of $j\alpha$, $0\le j\le i$,
two have circular distance at most $1/(i+1)$. Subtracting the corresponding
multiples gives the required integers. Since $m_i\alpha>1$, we also have
$n_i>0$.

Consequently $n_i\log2-m_i\log3$ tends to zero. Exponentiating gives
the desired limit. $\square$
-/

namespace Bariz.Turkey.TST1994.P5

open Filter Real
open scoped Topology

private lemma approx (α : ℝ) (ha : 1 < α) (i : ℕ) :
    ∃ n m : ℕ, 0 < n ∧ 0 < m ∧ |(m : ℝ) * α - n| ≤ 1 / (i + 1 : ℝ) := by
  obtain ⟨j, k, hk, _, e⟩ := exists_int_int_abs_mul_sub_le α (Nat.succ_pos i)
  have he : |(k : ℝ) * α - j| ≤ 1 / (i + 1 : ℝ) := by
    refine e.trans ?_
    rw [Nat.cast_succ]
    gcongr
    linarith
  have kp : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have jp : 0 < (j : ℝ) := by
    have b : (1 : ℝ) / (i + 1 : ℝ) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; simp
    nlinarith [(abs_le.mp (he.trans b)).2]
  have hj : 0 < j := by exact_mod_cast jp
  refine ⟨j.toNat, k.toNat, by omega, by omega, ?_⟩
  rw [show (k.toNat : ℝ) = k by exact_mod_cast Int.toNat_of_nonneg hk.le,
    show (j.toNat : ℝ) = j by exact_mod_cast Int.toNat_of_nonneg hj.le]
  exact he

public theorem solution :
    ∃ n m : ℕ → ℕ, (∀ i, 0 < n i) ∧ (∀ i, 0 < m i) ∧
      Tendsto (fun i => (2 : ℝ) ^ n i / 3 ^ m i) atTop (𝓝 1) := by
  have lp := log_pos (show (1 : ℝ) < 2 by norm_num)
  have ha : 1 < log 3 / log 2 := by
    rw [one_lt_div lp]
    exact log_lt_log (by norm_num) (by norm_num)
  choose n m hn hm h using approx _ ha
  refine ⟨n, m, hn, hm, ?_⟩
  have lim : Tendsto (fun i => (m i : ℝ) * (log 3 / log 2) - n i) atTop (𝓝 0) := by
    have t : Tendsto (fun i : ℕ => (1 : ℝ) / (i + 1 : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using t.neg) t
      (fun i => (abs_le.mp (h i)).1) (fun i => (abs_le.mp (h i)).2)
  have t := (lim.mul_const (-log 2)).rexp
  rw [zero_mul, exp_zero] at t
  refine t.congr fun i => ?_
  rw [show ((m i : ℝ) * (log 3 / log 2) - n i) * -log 2 =
      n i * log 2 - m i * log 3 by field_simp; ring,
    exp_sub, exp_nat_mul, exp_nat_mul, exp_log (by norm_num), exp_log (by norm_num)]

end Bariz.Turkey.TST1994.P5
