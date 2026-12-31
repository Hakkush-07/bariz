module

public import Mathlib.Analysis.InnerProductSpace.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Akdeniz University Mathematical Olympiad 1999, High Schools 1 and 2, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1192231p5819931)

## Restatement

Let $C$ be a fixed point in a circle with center $O$. As a chord $AB$ of
the circle varies subject to $AB\parallel OC$, prove that $AC^2+BC^2$ is
constant.

## Solution

Let $M$ be the midpoint of $AB$ and let $r$ be the radius. Since $OM$ is
perpendicular to $AB$ and hence to $OC$, we have $CM^2=OM^2+OC^2$.
By the median formula,
$$
AC^2+BC^2=2(CM^2+AM^2)=2(r^2+OC^2).
$$
This holds for any fixed point $C$, in particular giving $4r^2$ if
$C$ is on the circle. $\square$
-/

namespace Bariz.Turkey.Akdeniz1999.P1_2_5

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- For vectors based at O, C is parallel to A − B, so its scalar product with
A + B is zero. This also handles a diameter and C = O. -/
lemma radial {A B C : V} {r : ℝ} (ha : ‖A‖ = r) (hb : ‖B‖ = r)
    (parallel : ∃ t : ℝ, C = t • (A - B)) :
    ‖A - C‖ ^ 2 + ‖B - C‖ ^ 2 = 2 * (r ^ 2 + ‖C‖ ^ 2) := by
  obtain ⟨t, rfl⟩ := parallel
  rw [norm_sub_sq_real A, norm_sub_sq_real B, real_inner_smul_right, real_inner_smul_right,
    inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    real_inner_comm A B, ha, hb]
  ring

public theorem solution {O A B C : V} {r : ℝ} (ha : dist A O = r) (hb : dist B O = r)
    (parallel : ∃ t : ℝ, C - O = t • (A - B)) :
    dist A C ^ 2 + dist B C ^ 2 = 2 * (r ^ 2 + dist C O ^ 2) := by
  simp only [dist_eq_norm] at *
  rw [← sub_sub_sub_cancel_right A C O, ← sub_sub_sub_cancel_right B C O]
  apply radial ha hb
  rwa [sub_sub_sub_cancel_right]

end Bariz.Turkey.Akdeniz1999.P1_2_5
