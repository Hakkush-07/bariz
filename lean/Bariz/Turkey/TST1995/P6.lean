module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 1995, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h417055p2350231)

## Restatement

Let $x_1=1$ and $x_{n+1}=x_n+\sqrt[3]{x_n}$ for every $n\ge1$.
Show that there are real numbers $a,b$ such that
$$
\lim_{n\to\infty}\frac{x_n}{an^b}=1.
$$

## Solution

We have $x_n\ge n$ by induction. Put $y_n=\sqrt[3]{x_n}$ and
$r_n=y_{n+1}/y_n$. Since $y_n\to\infty$ and $r_n^3=1+1/y_n^2$,
we have $r_n\to1$. Factoring the differences of cubes and squares gives
$$
y_{n+1}^2-y_n^2
=\frac{(y_{n+1}^3-y_n^3)(y_{n+1}+y_n)}
       {y_{n+1}^2+y_{n+1}y_n+y_n^2}
=\frac{r_n+1}{r_n^2+r_n+1}\longrightarrow\frac23.
$$
The arithmetic means of the differences have the same limit.
Telescoping yields $y_n^2/n\to2/3$. Raising to the power $3/2$ gives
$x_n/n^{3/2}\to(2/3)^{3/2}$, so we can take $a=(2/3)^{3/2}$ and
$b=3/2$. $\square$
-/

namespace Bariz.Turkey.TST1995.P6

open Filter Finset Real
open scoped Topology

private lemma diff {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hc : v ^ 3 = u ^ 3 + u) :
    (v / u + 1) / ((v / u) ^ 2 + v / u + 1) = v ^ 2 - u ^ 2 := by
  field_simp
  linarith only [congrArg (fun t => (u + v) * t) hc]

private lemma increments (y : ℕ → ℝ) (pos : ∀ n ≥ 1, 0 < y n)
    (lim : Tendsto y atTop atTop) (hc : ∀ n ≥ 1, y (n + 1) ^ 3 = y n ^ 3 + y n) :
    Tendsto (fun n => y (n + 1) ^ 2 - y n ^ 2) atTop (𝓝 (2 / 3)) := by
  let r (n) := y (n + 1) / y n
  have cube : Tendsto (fun n => r n ^ 3) atTop (𝓝 1) := by
    have t := (lim.inv_tendsto_atTop.pow 2).const_add 1
    norm_num at t
    refine t.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hp := pos n hn
    unfold r
    rw [div_pow, hc n hn]
    field_simp
  have ratio : Tendsto r atTop (𝓝 1) := by
    have t := cube.rpow_const (p := (↑(3 : ℕ) : ℝ)⁻¹) (.inl one_ne_zero)
    rw [one_rpow] at t
    refine t.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact pow_rpow_inv_natCast (div_pos (pos _ (by omega)) (pos n hn)).le (by decide)
  have t := (ratio.add_const 1).div (((ratio.pow 2).add ratio).add_const 1) (by norm_num)
  norm_num at t
  refine t.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact diff (pos n hn) (pos _ (by omega)) (hc n hn)

private lemma average (y : ℕ → ℝ)
    (h : Tendsto (fun n => y (n + 1) ^ 2 - y n ^ 2) atTop (𝓝 (2 / 3))) :
    Tendsto (fun n => y n ^ 2 / (n : ℝ)) atTop (𝓝 (2 / 3)) := by
  have t := h.cesaro.add (tendsto_inv_atTop_nhds_zero_nat.mul_const (y 0 ^ 2))
  rw [zero_mul, add_zero] at t
  refine t.congr fun n => ?_
  rw [sum_range_sub (fun i => y i ^ 2)]
  ring

public theorem solution (x : ℕ → ℝ) (first : x 1 = 1)
    (step : ∀ n ≥ 1, x (n + 1) = x n + x n ^ (1 / 3 : ℝ)) :
    ∃ a b : ℝ, Tendsto (fun n => x n / (a * (n : ℝ) ^ b)) atTop (𝓝 1) := by
  let y (n) := x n ^ (1 / 3 : ℝ)
  have lower (n : ℕ) (hn : 1 ≤ n) : (n : ℝ) ≤ x n := by
    induction n, hn using Nat.le_induction with
    | base => simp [first]
    | succ n hn ih =>
      have hp : 1 ≤ (n : ℝ) := by exact_mod_cast hn
      rw [step n hn, Nat.cast_succ]
      exact add_le_add ih (one_le_rpow (hp.trans ih) (by norm_num))
  have xp (n) (hn : 1 ≤ n) : 0 < x n := lt_of_lt_of_le (by positivity) (lower n hn)
  have pos (n) (hn : 1 ≤ n) : 0 < y n := rpow_pos_of_pos (xp n hn) _
  have cube (n) (hn : 1 ≤ n) : y n ^ 3 = x n := by
    simpa [y, one_div] using rpow_inv_natCast_pow (xp n hn).le (show (3 : ℕ) ≠ 0 by decide)
  have lim : Tendsto x atTop atTop :=
    tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨1, lower⟩) tendsto_natCast_atTop_atTop
  have hy : Tendsto y atTop atTop :=
    (tendsto_rpow_atTop (show 0 < (1 / 3 : ℝ) by norm_num)).comp lim
  have d := increments y pos hy (by
    intro n hn
    rw [cube (n + 1) (by omega), cube n hn]
    exact step n hn)
  let a := (2 / 3 : ℝ) ^ (3 / 2 : ℝ)
  have ha : 0 < a := by unfold a; positivity
  have t := ((average y d).rpow_const (p := 3 / 2) (.inl (by norm_num))).div_const a
  rw [div_self ha.ne'] at t
  refine ⟨a, 3 / 2, t.congr' ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have e : (y n ^ 2) ^ (3 / 2 : ℝ) = x n := by
    rw [← rpow_natCast_mul (pos n hn).le, show (↑(2 : ℕ) : ℝ) * (3 / 2) = 3 by norm_num,
      rpow_ofNat, cube n hn]
  rw [div_rpow (sq_nonneg _) (Nat.cast_nonneg _) _, e, div_div, mul_comm _ a]

end Bariz.Turkey.TST1995.P6
