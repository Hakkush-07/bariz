module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Turkey JBMO Team Selection Test 2012, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h481772p2698638)

## Restatement

Let $a,b,c$ be the side lengths of a triangle, $r$ its inradius and
$r_a,r_b,r_c$ the exradii opposite the corresponding sides. Prove that
$$
\frac{a+b+c}{\sqrt{a^2+b^2+c^2}}
\le\frac{2\sqrt{r_a^2+r_b^2+r_c^2}}{r_a+r_b+r_c-3r}.
$$

## Solution

Let $s$ be the semiperimeter and $\Delta$ the area of the triangle. Since
$$
sr=(s-a)r_a=(s-b)r_b=(s-c)r_c=\Delta,
$$
we have
$$
s(r_a+r_b+r_c-3r)=ar_a+br_b+cr_c>0.
$$
By Cauchy–Schwarz the right side is at most
$\sqrt{a^2+b^2+c^2}\sqrt{r_a^2+r_b^2+r_c^2}$, which proves the claim.
$\square$

## Formalization

We use the area formulas above to specify the radii in terms of the side
lengths. The common area cancels, so its value is immaterial.
-/

namespace Bariz.Turkey.JTST2012.P5

public theorem solution {a b c s r ra rb rc : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hs : 2 * s = a + b + c)
    (pa : 0 < ra) (pb : 0 < rb) (pc : 0 < rc)
    (ea : (s - a) * ra = s * r) (eb : (s - b) * rb = s * r) (ec : (s - c) * rc = s * r) :
    (a + b + c) / √(a ^ 2 + b ^ 2 + c ^ 2) ≤
      2 * √(ra ^ 2 + rb ^ 2 + rc ^ 2) / (ra + rb + rc - 3 * r) := by
  have area : s * (ra + rb + rc - 3 * r) = a * ra + b * rb + c * rc := by
    linarith only [ea, eb, ec]
  have pos : 0 < ra + rb + rc - 3 * r := by
    apply pos_of_mul_pos_right _ (show 0 ≤ s by linarith)
    rw [area]
    positivity
  rw [div_le_div_iff₀ (by positivity) pos, ← hs, mul_assoc, area, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  linarith only [sq_nonneg (a * rb - b * ra), sq_nonneg (b * rc - c * rb),
    sq_nonneg (c * ra - a * rc)]

end Bariz.Turkey.JTST2012.P5
