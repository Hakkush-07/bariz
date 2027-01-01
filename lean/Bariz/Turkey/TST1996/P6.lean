module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 1996, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h433855p2451156)

## Restatement

Determine all pairs of positive reals $(a,b)$ for which every real
sequence $(x_n)$ satisfies
$$
ax_{n+1}-bx_n\to0\quad\Longrightarrow\quad x_n\to0.
$$

## Solution

Write $r=b/a$. If $r\ge1$, take $x_n=r^n$. The differences vanish
identically, yet every term is at least $1$.

Suppose now $0<r<1$ and let $\varepsilon>0$. For some $N$ we have
$$
|x_{n+1}-rx_n|<(1-r)\varepsilon/2
$$
whenever $n\ge N$. By the triangle inequality and induction,
$$
|x_{N+k}|\le r^k|x_N|+\varepsilon/2
$$
for all $k\ge0$. Since $r^k\to0$, the right side is eventually less than
$\varepsilon$. Therefore $x_n\to0$, and the answer is $a>b>0$. $\square$
-/

namespace Bariz.Turkey.TST1996.P6

open Filter
open scoped Topology

private lemma contract {x : ℕ → ℝ} {r : ℝ} (hr : 0 < r) (lt : r < 1)
    (h : Tendsto (fun n => x (n + 1) - r * x n) atTop (𝓝 0)) :
    Tendsto x atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at h ⊢
  intro ε he
  obtain ⟨N, hN⟩ := h ((1 - r) * ε / 2) (by have := sub_pos.mpr lt; positivity)
  have bound (k : ℕ) : |x (N + k)| ≤ r ^ k * |x N| + ε / 2 := by
    induction k with
    | zero => simp only [add_zero, pow_zero, one_mul, le_add_iff_nonneg_right]; positivity
    | succ k ih =>
      have step := hN (N + k) (by omega)
      rw [Real.dist_eq, sub_zero] at step
      have t := abs_sub_abs_le_abs_sub (x (N + k + 1)) (r * x (N + k))
      rw [abs_mul, abs_of_pos hr] at t
      rw [← Nat.add_assoc, pow_succ]
      linarith only [t, step, mul_le_mul_of_nonneg_left ih hr.le]
  have small := (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le lt).mul_const |x N|
  rw [zero_mul] at small
  obtain ⟨K, hK⟩ := eventually_atTop.1 (small.eventually (gt_mem_nhds (half_pos he)))
  refine ⟨N + K, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, ← Nat.add_sub_of_le (show N ≤ n by omega)]
  linarith only [bound (n - N), hK (n - N) (by omega)]

public theorem solution {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∀ x : ℕ → ℝ, Tendsto (fun n => a * x (n + 1) - b * x n) atTop (𝓝 0) →
      Tendsto x atTop (𝓝 0)) ↔ b < a := by
  constructor
  · intro h
    by_contra! bad
    have r := (one_le_div ha).mpr bad
    have t := h (fun n => (b / a) ^ n) (by
      refine tendsto_const_nhds.congr fun n => ?_
      rw [pow_succ]
      field_simp
      ring)
    have : (1 : ℝ) ≤ 0 := ge_of_tendsto' t fun n => one_le_pow₀ r
    norm_num at this
  · intro lt x hx
    apply contract (div_pos hb ha) ((div_lt_one ha).mpr lt)
    have h := hx.div_const a
    rw [zero_div] at h
    refine h.congr fun n => ?_
    field_simp

end Bariz.Turkey.TST1996.P6
