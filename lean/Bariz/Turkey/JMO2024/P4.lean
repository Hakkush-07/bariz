module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Equiv.Fin.Rotate

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Junior Mathematical Olympiad 2024, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3466030p33505474)

## Restatement

Let $n \ge 2$ be an integer and let $a_1,\ldots,a_n > 1$ be real numbers. With
$a_{n+1} = a_1$, prove that
$$
\prod_{i=1}^n \left(a_i a_{i+1} - \frac{1}{a_i a_{i+1}}\right)
\ge 2^n \prod_{i=1}^n \left(a_i - \frac{1}{a_i}\right).
$$

## Solution

We can replace $a_{i+1}$ by $a_{\sigma(i)}$ for any permutation $\sigma$.
Put $f(x) = x - 1/x$. For $x,y > 1$ we have
$$
f(xy) - f(x) - f(y) = \frac{(x-1)(y-1)(xy-1)}{xy} \ge 0.
$$
Writing $u_i = f(a_i) > 0$, each factor on the left is therefore at least
$u_i + u_{\sigma(i)}$. By AM–GM,
$$
(u_i + u_{\sigma(i)})^2 \ge 4u_i u_{\sigma(i)}.
$$
Multiply over all $i$. Since $\sigma$ is a permutation, each $u_i$ occurs twice
on the right. Taking square roots gives
$\prod_i (u_i + u_{\sigma(i)}) \ge 2^n \prod_i u_i$.
The original inequality follows by taking the cyclic shift. $\square$
-/

namespace Bariz.Turkey.JMO2024.P4

lemma pair_factor_ge_sum {x y : ℝ} (hx : 1 < x) (hy : 1 < y) :
    (x - 1 / x) + (y - 1 / y) ≤ x * y - 1 / (x * y) := by
  have hxy : 1 < x * y := one_lt_mul hx.le hy
  have numerator := mul_pos (mul_pos (sub_pos.mpr hx) (sub_pos.mpr hy)) (sub_pos.mpr hxy)
  rw [← sub_nonneg]
  calc
    0 ≤ (x - 1) * (y - 1) * (x * y - 1) / (x * y) :=
      (div_pos numerator (zero_lt_one.trans hxy)).le
    _ = _ := by
      field_simp
      ring

lemma permutation_am_gm {n : ℕ} (σ : Equiv.Perm (Fin n)) (u : Fin n → ℝ) (hu : ∀ i, 0 ≤ u i) :
    2 ^ n * ∏ i, u i ≤ ∏ i, (u i + u (σ i)) := by
  have perm : (∏ i, u (σ i)) = ∏ i, u i := Equiv.prod_comp σ u
  apply le_of_sq_le_sq _ (Finset.prod_nonneg fun i _ => add_nonneg (hu i) (hu _))
  calc
    (2 ^ n * ∏ i, u i) ^ 2
        = 4 ^ n * (∏ i, u i) * ∏ i, u (σ i) := by
            rw [mul_pow, pow_right_comm, perm, sq (∏ i, u i), mul_assoc]
            norm_num
    _ = ∏ i, 4 * u i * u (σ i) := by
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Fin.prod_const]
    _ ≤ ∏ i, (u i + u (σ i)) ^ 2 :=
          Finset.prod_le_prod₀
            (fun i _ => mul_nonneg (mul_nonneg zero_le_four (hu i)) (hu _))
            fun i _ => four_mul_le_sq_add _ _
    _ = _ := Finset.prod_pow _ _ _

/-- Each variable occurs once in each position of a pair. -/
public theorem permutation_product {n : ℕ} (σ : Equiv.Perm (Fin n))
    (a : Fin n → ℝ) (ha : ∀ i, 1 < a i) :
    (∏ i, (a i * a (σ i) - 1 / (a i * a (σ i)))) ≥
      2 ^ n * ∏ i, (a i - 1 / a i) := by
  let u (i : Fin n) := a i - 1 / a i
  have hu (i : Fin n) : 0 ≤ u i := by
    unfold u
    rw [one_div]
    exact sub_nonneg.mpr ((inv_le_one_of_one_le₀ (ha i).le).trans (ha i).le)
  refine (permutation_am_gm σ u hu).trans ?_
  exact Finset.prod_le_prod₀ (fun i _ => add_nonneg (hu i) (hu _))
    fun i _ => pair_factor_ge_sum (ha i) (ha _)

public theorem solution {n : ℕ} (_hn : 2 ≤ n) (a : Fin n → ℝ) (ha : ∀ i, 1 < a i) :
    (∏ i, (a i * a (finRotate n i) - 1 / (a i * a (finRotate n i)))) ≥
      2 ^ n * ∏ i, (a i - 1 / a i) :=
  permutation_product (finRotate n) a ha

end Bariz.Turkey.JMO2024.P4
