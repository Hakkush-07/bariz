module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Mathematical Olympiad 2000, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h434175p2452271)

## Restatement

A circle has center $O$, and $A\ne O$ is fixed inside it.
For each point $B$ on the circle off the line $OA$, the internal
bisector of $\angle AOB$ meets $AB$ at $P_B$. Find the locus of $P_B$.

## Solution

Scale the radius to $1$ and take $O=(0,0)$ and $A=(a,0)$.
Write $B=(u,v)$, so $u^2+v^2=1$ and $v\ne0$. By the angle bisector
theorem, $AP_B:P_BB=a:1$, hence
$$
P_B=\left(k(1+u),kv\right),\qquad k=\frac{a}{1+a}.
$$
As $(u,v)$ runs through the unit circle with its two horizontal
endpoints removed, this formula gives the entire circle of center
$(k,0)$ and radius $k$ except $(0,0)$ and $(2k,0)$. $\square$
-/

namespace Bariz.Turkey.MO2000.P1

@[expose] public def locus (a : ℝ) : Set (ℝ × ℝ) :=
  {P | ∃ u v : ℝ, u ^ 2 + v ^ 2 = 1 ∧ v ≠ 0 ∧
    (1 + a) * P.1 = a + a * u ∧ (1 + a) * P.2 = a * v}

public theorem solution {a : ℝ} (ha : 0 < a) :
    locus a = {P | (P.1 - a / (1 + a)) ^ 2 + P.2 ^ 2 = (a / (1 + a)) ^ 2 ∧ P.2 ≠ 0} := by
  let k := a / (1 + a)
  have hk : 0 < k := by unfold k; positivity
  have ek : (1 + a) * k = a := mul_div_cancel₀ _ (by positivity)
  ext ⟨x, y⟩
  change (∃ u v : ℝ, u ^ 2 + v ^ 2 = 1 ∧ v ≠ 0 ∧ (1 + a) * x = a + a * u ∧
    (1 + a) * y = a * v) ↔ (x - k) ^ 2 + y ^ 2 = k ^ 2 ∧ y ≠ 0
  constructor
  · rintro ⟨u, v, h, hv, hx, hy⟩
    have ex : x - k = k * u := by
      apply mul_left_cancel₀ (by positivity : 1 + a ≠ 0)
      linear_combination hx - (1 + u) * ek
    have ey : y = k * v := by
      apply mul_left_cancel₀ (by positivity : 1 + a ≠ 0)
      linear_combination hy - v * ek
    rw [ex, ey]
    exact ⟨by linear_combination k ^ 2 * h, mul_ne_zero hk.ne' hv⟩
  · rintro ⟨h, hy⟩
    refine ⟨(x - k) / k, y / k, ?_, div_ne_zero hy hk.ne', ?_, ?_⟩
    · field_simp
      linarith
    · field_simp
      linear_combination x * ek
    · field_simp
      linear_combination ek

end Bariz.Turkey.MO2000.P1
