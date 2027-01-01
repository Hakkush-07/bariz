module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Turkey Team Selection Test 2009, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h269250p1459066)

## Restatement

The incircle of triangle $ABC$ touches $BC,CA,AB$ at $A_1,B_1,C_1$,
respectively. Prove that
$$
\sqrt{\frac{AB_1}{AB}}+\sqrt{\frac{BC_1}{BC}}+\sqrt{\frac{CA_1}{CA}}
\le\frac3{\sqrt2}.
$$

## Solution

Set $x=AB_1=AC_1$, $y=BC_1=BA_1$ and $z=CA_1=CB_1$. Put
$D=(x+y)(y+z)(z+x)$. By Cauchy–Schwarz,
$$
D\left(\sum_{\rm cyc}\sqrt{\frac{x}{x+y}}\right)^2
=\left(\sum_{\rm cyc}\sqrt{x(y+z)}\sqrt{z+x}\right)^2
\le4(xy+yz+zx)(x+y+z)=4(D+xyz).
$$
Since $D\ge8xyz$ by AM–GM, the claim follows. $\square$
-/

namespace Bariz.Turkey.TST2009.P5

private lemma cross {u v d x y a b : ℝ} (hd : 0 < d) (hx : 0 < x) (hy : 0 < y)
    (hu : d * u ^ 2 = x * a) (hv : d * v ^ 2 = y * b) :
    2 * d * u * v ≤ x * b + y * a := by
  apply le_of_mul_le_mul_left _ (mul_pos hx hy)
  linear_combination d * sq_nonneg (y * u - x * v) + y ^ 2 * hu + x ^ 2 * hv

public theorem solution {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    √(x / (x + y)) + √(y / (y + z)) + √(z / (z + x)) ≤ 3 / √2 := by
  let D := (x + y) * (y + z) * (z + x)
  have hd : 0 < D := by unfold D; positivity
  have a : D * √(x / (x + y)) ^ 2 = (z + x) * (x * (y + z)) := by
    rw [Real.sq_sqrt (by positivity)]
    unfold D
    field_simp
  have b : D * √(y / (y + z)) ^ 2 = (x + y) * (y * (z + x)) := by
    rw [Real.sq_sqrt (by positivity)]
    unfold D
    field_simp
  have c : D * √(z / (z + x)) ^ 2 = (y + z) * (z * (x + y)) := by
    rw [Real.sq_sqrt (by positivity)]
    unfold D
    field_simp
  have ub : 8 * x * y * z ≤ D := by
    unfold D
    linarith only [show 0 ≤ x * (y - z) ^ 2 + y * (z - x) ^ 2 + z * (x - y) ^ 2 by positivity]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  apply le_of_mul_le_mul_left _ hd
  have ab := cross hd (add_pos hz hx) (add_pos hx hy) a b
  have bc := cross hd (add_pos hx hy) (add_pos hy hz) b c
  have ca := cross hd (add_pos hy hz) (add_pos hz hx) c a
  unfold D at ub a b c ab bc ca ⊢
  linarith only [a, b, c, ab, bc, ca, ub]

end Bariz.Turkey.TST2009.P5
