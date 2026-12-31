module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey Mathematical Olympiad 2020, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2479376p20801868)

## Restatement

Find the minimum over positive real numbers $x,y,z$ of
$$
2\sqrt{(x+y+z)\left(\frac1x+\frac1y+\frac1z\right)}
-\sqrt{\left(1+\frac xy\right)\left(1+\frac yz\right)}.
$$

## Solution

Notice that the second radical equals
$$
R=\sqrt{(x+y)\left(\frac1y+\frac1z\right)}.
$$
Hence by Cauchy–Schwarz the first radical is at least
$R+\sqrt{z/x}$. Applying Cauchy–Schwarz again gives
$R\ge 1+\sqrt{x/z}$. Thus the expression is at least
$$
R+2\sqrt{\frac zx}\ge1+\sqrt{\frac xz}+2\sqrt{\frac zx}\ge1+2\sqrt2
$$
by AM–GM. Equality holds for $(x,y,z)=(2,\sqrt2,1)$. $\square$
-/

namespace Bariz.Turkey.MO2020.P3

open Real

@[expose] public noncomputable def value (x y z : ℝ) :=
  2 * √((x + y + z) * (1 / x + 1 / y + 1 / z)) - √((1 + x / y) * (1 + y / z))

private lemma amgm {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 2 * √(a * b) ≤ a + b := by
  rw [Real.sqrt_mul ha]
  nlinarith [sq_nonneg (√a - √b), Real.sq_sqrt ha, Real.sq_sqrt hb]

private lemma cauchy {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    √(a * c) + √(b * d) ≤ √((a + b) * (c + d)) := by
  apply le_sqrt_of_sq_le
  have cross := amgm (mul_nonneg ha hd) (mul_nonneg hb hc)
  rw [show a * d * (b * c) = a * c * (b * d) by ring, Real.sqrt_mul (mul_nonneg ha hc)] at cross
  linarith [Real.sq_sqrt (mul_nonneg ha hc), Real.sq_sqrt (mul_nonneg hb hd)]

private lemma lower {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    1 + 2 * √2 ≤ value x y z := by
  have first := cauchy (add_pos hx hy).le hz.le (show 0 ≤ 1 / y + 1 / z by positivity)
    (show 0 ≤ 1 / x by positivity)
  rw [show (x + y) * (1 / y + 1 / z) = (1 + x / y) * (1 + y / z) by field_simp; ring,
    mul_one_div, add_comm (1 / y + 1 / z), ← add_assoc] at first
  have second := cauchy (show (0 : ℝ) ≤ 1 by norm_num) (show 0 ≤ x / y by positivity)
    (show (0 : ℝ) ≤ 1 by norm_num) (show 0 ≤ y / z by positivity)
  rw [one_mul, Real.sqrt_one, div_mul_div_cancel₀ hy.ne'] at second
  have third := amgm (Real.sqrt_nonneg (x / z)) (show 0 ≤ 2 * √(z / x) by positivity)
  have eq : √(x / z) * (2 * √(z / x)) = 2 := by
    rw [mul_left_comm, ← Real.sqrt_mul (by positivity), div_mul_div_cancel₀ hz.ne',
      div_self hx.ne', Real.sqrt_one, mul_one]
  rw [eq] at third
  unfold value
  linarith

public theorem solution :
    IsLeast {t | ∃ x y z : ℝ, 0 < x ∧ 0 < y ∧ 0 < z ∧ value x y z = t} (1 + 2 * √2) := by
  constructor
  · refine ⟨2, √2, 1, by norm_num, by positivity, by norm_num, ?_⟩
    have sq : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
    have inv : 1 / √2 = √2 / 2 := by
      rw [div_eq_div_iff (by positivity) (by norm_num)]
      linarith
    have div : 2 / √2 = √2 := by
      rw [div_eq_iff (by positivity)]
      linarith
    unfold value
    rw [inv, div, div_one, div_one,
      show (2 + √2 + 1) * (1 / 2 + √2 / 2 + 1) = (1 + 3 * √2 / 2) ^ 2 by linarith,
      Real.sqrt_sq (by positivity), Real.sqrt_mul_self (by positivity)]
    ring
  · rintro _ ⟨x, y, z, hx, hy, hz, rfl⟩
    exact lower hx hy hz

end Bariz.Turkey.MO2020.P3
