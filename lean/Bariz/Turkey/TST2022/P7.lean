module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2022, Problem 7

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2800677p24671061)

## Restatement

Let $x,y,z$ be positive real numbers. Find the minimum value of
$$
xy+yz+zx+\frac1x+\frac2y+\frac5z.
$$

## Solution

**Answer.** $3\sqrt[3]{36}$.

Put $t=\sqrt[3]6$, $a=3x/t$, $b=2y/t$ and $c=z/t$.
Multiplying the expression by $t$, we get
$$
\left(ab+\frac1a+\frac1b\right)
+3\left(bc+\frac1b+\frac1c\right)
+2\left(ca+\frac1c+\frac1a\right).
$$
Each parenthesis is at least $3$ by AM–GM. Thus the expression is at
least $18/t=3t^2$, with equality for $a=b=c=1$, i.e.
$(x,y,z)=(t/3,t/2,t)$. $\square$
-/

namespace Bariz.Turkey.TST2022.P7

@[expose] public noncomputable def value (x y z : ℝ) :=
  x * y + y * z + z * x + 1 / x + 2 / y + 5 / z

private noncomputable def pair (a b : ℝ) := a * b + 1 / a + 1 / b

/-- Three-term AM–GM for ab, 1/a and 1/b. -/
private lemma amgm {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 3 ≤ pair a b := by
  let p := Real.sqrt (a * b)
  have hp : 0 < p := by unfold p; positivity
  have sq : p ^ 2 = a * b := Real.sq_sqrt (by positivity)
  have ab : 2 * p ≤ a + b := by
    nlinarith [sq_nonneg (a - b)]
  have nonneg := mul_nonneg (mul_nonneg hp.le (sq_nonneg (p - 1)))
    (show 0 ≤ p + 2 by positivity)
  have bound : 3 * (a * b) ≤ (a * b) ^ 2 + a + b := by
    rw [← sq]
    linarith
  unfold pair
  field_simp
  linarith

private lemma scaled {x y z t : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (ht : 0 < t) (cube : t ^ 3 = 6) :
    t * value x y z =
      pair (3 * x / t) (2 * y / t) + 3 * pair (2 * y / t) (z / t) +
        2 * pair (z / t) (3 * x / t) := by
  unfold value pair
  field_simp
  ring_nf
  rw [cube]
  ring

public theorem minimum {t : ℝ} (ht : 0 < t) (cube : t ^ 3 = 6) :
    IsLeast {s | ∃ x y z : ℝ, 0 < x ∧ 0 < y ∧ 0 < z ∧ value x y z = s} (3 * t ^ 2) := by
  have target : t * (3 * t ^ 2) = 18 := by linarith
  constructor
  · refine ⟨t / 3, t / 2, t, by positivity, by positivity, ht, ?_⟩
    apply mul_left_cancel₀ ht.ne'
    rw [scaled (by positivity) (by positivity) ht ht cube, target,
      show 3 * (t / 3) = t by ring, show 2 * (t / 2) = t by ring, div_self ht.ne']
    norm_num [pair]
  · rintro _ ⟨x, y, z, hx, hy, hz, rfl⟩
    apply le_of_mul_le_mul_left _ ht
    rw [target, scaled hx hy hz ht cube]
    have a : 0 < 3 * x / t := by positivity
    have b : 0 < 2 * y / t := by positivity
    have c : 0 < z / t := by positivity
    linarith [amgm a b, amgm b c, amgm c a]

public theorem solution :
    IsLeast {s | ∃ x y z : ℝ, 0 < x ∧ 0 < y ∧ 0 < z ∧ value x y z = s}
      (3 * ((6 : ℝ) ^ (1 / 3 : ℝ)) ^ 2) := by
  apply minimum (by positivity)
  simpa using Real.rpow_inv_natCast_pow (by norm_num : (0 : ℝ) ≤ 6) (by decide : 3 ≠ 0)

end Bariz.Turkey.TST2022.P7
