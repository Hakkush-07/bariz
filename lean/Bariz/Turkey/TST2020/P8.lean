module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.IntermediateValue

/-!
# Turkey Team Selection Test 2020, Problem 8

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2026356p14263655)

## Restatement

Find the minimum of
$$
\frac{xyz(x + y + z)+(xy+yz+zx)(1-xyz)}{xyz\sqrt{1-xyz}}
$$
for $0<x,y,z<1$.

## Solution

Put $s=\sqrt{1-xyz}$. The expression is
$$
\left(\frac xs+\frac sx\right)+
\left(\frac ys+\frac sy\right)+
\left(\frac zs+\frac sz\right)\ge6
$$
by AM–GM. Equality holds when $x=y=z=s$, so we need $s^3+s^2=1$.
Such an $s\in(0,1)$ exists by continuity. Hence the minimum is $6$.
$\square$
-/

namespace Bariz.Turkey.TST2020.P8

open Real

@[expose] public noncomputable def value (x y z : ℝ) : ℝ :=
  (x * y * z * (x + y + z) + (x * y + y * z + z * x) * (1 - x * y * z)) /
    (x * y * z * √(1 - x * y * z))

public theorem solution :
    IsLeast {t | ∃ x y z : ℝ, x ∈ Set.Ioo 0 1 ∧ y ∈ Set.Ioo 0 1 ∧
      z ∈ Set.Ioo 0 1 ∧ value x y z = t} 6 := by
  constructor
  · have cont : Continuous (fun s : ℝ => s ^ 3 + s ^ 2) :=
      (continuous_id.pow 3).add (continuous_id.pow 2)
    obtain ⟨s, hs, root⟩ := intermediate_value_Ioo (zero_le_one' ℝ) cont.continuousOn
      (show (1 : ℝ) ∈ Set.Ioo (0 ^ 3 + 0 ^ 2) (1 ^ 3 + 1 ^ 2) by constructor <;> norm_num)
    have sq : 1 - s * s * s = s ^ 2 := by dsimp at root; linarith
    refine ⟨s, s, s, hs, hs, hs, ?_⟩
    have pos := hs.1
    rw [value, sq, sqrt_sq pos.le, div_eq_iff (by positivity)]
    ring
  · rintro _ ⟨x, y, z, ⟨hx, x₁⟩, ⟨hy, y₁⟩, ⟨hz, z₁⟩, rfl⟩
    have xy : x * y < 1 := by nlinarith
    have pos : 0 < 1 - x * y * z := by nlinarith
    let s := √(1 - x * y * z)
    rw [value, le_div_iff₀ (by positivity)]
    have h : 1 - x * y * z = s ^ 2 := (sq_sqrt pos.le).symm
    change 6 * (x * y * z * s) ≤ _
    rw [h]
    linarith [mul_nonneg (mul_pos hy hz).le (sq_nonneg (x - s)),
      mul_nonneg (mul_pos hz hx).le (sq_nonneg (y - s)),
      mul_nonneg (mul_pos hx hy).le (sq_nonneg (z - s))]

end Bariz.Turkey.TST2020.P8
