module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2004, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h490130p2748272)

## Restatement

Let $P$ be an interior point of triangle $ABC$. Prove that
$$
\min\{PA,PB,PC\}+PA+PB+PC<AB+BC+CA.
$$

## Solution

Write $x=PA$, $y=PB$, $z=PC$, and let $\alpha,\beta,\gamma$ be
the angles $BPC,CPA,APB$ divided by $\pi$. Each lies between $0$ and
$1$, and their sum is $2$.

By the cosine rule and strict concavity of sine on $[0,\pi/2]$,
$$
BC^2=(y-z)^2\cos^2\frac{\pi\alpha}{2}
 +(y+z)^2\sin^2\frac{\pi\alpha}{2}
 > (y+z)^2\alpha^2.
$$
Adding $BC>(y+z)\alpha$ and the other two inequalities gives
$$
AB+BC+CA>x+y+z+x(1-\alpha)+y(1-\beta)+z(1-\gamma).
$$
The last three terms sum to at least $\min\{x,y,z\}$, since their
coefficients are nonnegative and sum to $1$. $\square$
-/

namespace Bariz.Turkey.TST2004.P2

open Real

private lemma chord {x y c t : ℝ} (hx : 0 < x) (hy : 0 < y) (hc : 0 < c)
    (ht : 0 < t ∧ t < 1)
    (cosine : c ^ 2 = x ^ 2 + y ^ 2 - 2 * x * y * cos (π * t)) :
    (x + y) * t < c := by
  let u := π / 2 * t
  have hu : t < sin u := lt_sin_mul ht.1 ht.2
  have eq : c ^ 2 = ((x - y) * cos u) ^ 2 + ((x + y) * sin u) ^ 2 := by
    rw [show π * t = 2 * u by unfold u; ring, cos_two_mul] at cosine
    linear_combination cosine - (x + y) ^ 2 * sin_sq_add_cos_sq u
  have bound : (x + y) * sin u ≤ c := by
    nlinarith only [hc, eq, sq_nonneg ((x - y) * cos u)]
  exact (mul_lt_mul_of_pos_left hu (add_pos hx hy)).trans_le bound

public theorem solution {x y z a b c α β γ : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hα : 0 < α ∧ α < 1) (hβ : 0 < β ∧ β < 1) (hγ : 0 < γ ∧ γ < 1)
    (sum : α + β + γ = 2)
    (bc : a ^ 2 = y ^ 2 + z ^ 2 - 2 * y * z * cos (π * α))
    (ca : b ^ 2 = z ^ 2 + x ^ 2 - 2 * z * x * cos (π * β))
    (ab : c ^ 2 = x ^ 2 + y ^ 2 - 2 * x * y * cos (π * γ)) :
    min x (min y z) + x + y + z < a + b + c := by
  let m := min x (min y z)
  have xm : m ≤ x := min_le_left _ _
  have ym : m ≤ y := (min_le_right _ _).trans (min_le_left _ _)
  have zm : m ≤ z := (min_le_right _ _).trans (min_le_right _ _)
  have h₁ := mul_le_mul_of_nonneg_right xm (sub_nonneg.mpr hα.2.le)
  have h₂ := mul_le_mul_of_nonneg_right ym (sub_nonneg.mpr hβ.2.le)
  have h₃ := mul_le_mul_of_nonneg_right zm (sub_nonneg.mpr hγ.2.le)
  change m + x + y + z < _
  linear_combination chord hy hz ha hα bc + chord hz hx hb hβ ca + chord hx hy hc hγ ab
    + h₁ + h₂ + h₃ + (m - x - y - z) * sum

end Bariz.Turkey.TST2004.P2
