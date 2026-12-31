module

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Turkey JBMO Team Selection Test 2022, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2802490p24693091)

## Restatement

Let $ABCD$ be a convex quadrilateral with $\angle ABC=\angle BCD$.
The lines $AD$ and $BC$ meet at $P$. The parallel to $AB$ through $P$
meets $BD$ at $T$. Prove that $\angle ACB=\angle PCT$.

## Solution

Take $B=(0,0)$ and $C=(1,0)$. The angle condition lets us write
$$
A=(au,a),\qquad D=(1-du,d)
$$
with $a,d>0$. Convexity gives $1-2au>0$ and $1-2du>0$ by taking
the determinants at $A,D$. Write $P=(p,0)$ and $T=(p+tu,t)$.
Since $P$ lies on $AD$ and $T$ lies on $BD$,
$$
(a-d)p=a(1-2du),\qquad dp=t(1-2du).
$$
Hence $(a-d)t=ad$, and using the second equation once more gives
$a(p-1)=t(1-2au)$. Thus
$$
\overrightarrow{CP}=\frac ta(1-2au,0),\qquad
\overrightarrow{CT}=\frac ta(1-au,a).
$$
After removing the common factor, these two vectors point along the
reflections of $CB,CA$ in the vertical through $C$, proving the claim.
$\square$
-/

namespace Bariz.Turkey.JTST2022.P4

open InnerProductGeometry

/-- The two positive heights and the common cotangent u encode the
equal angles. The remaining inequalities are the turns at A and D. -/
public structure Figure (a d u p t : ℝ) : Prop where
  heights : 0 < a ∧ 0 < d
  convex : 0 < 1 - 2 * a * u ∧ 0 < 1 - 2 * d * u
  onAD : (a - d) * p = a * (1 - 2 * d * u)
  onBD : d * p = t * (1 - 2 * d * u)

public theorem solution {a d u p t : ℝ} (f : Figure a d u p t) :
    EuclideanGeometry.angle (⟨a * u, a⟩ : ℂ) 1 0 =
      EuclideanGeometry.angle (p : ℂ) 1 (⟨p + t * u, t⟩ : ℂ) := by
  obtain ⟨ha, hd⟩ := f.heights
  have eq : (a - d) * t = a * d := by
    apply mul_left_cancel₀ f.convex.2.ne'
    linear_combination d * f.onAD - (a - d) * f.onBD
  have nz := right_ne_zero_of_mul (eq.trans_ne (mul_pos ha hd).ne')
  have pos : a * (p - 1) = t * (1 - 2 * a * u) := by
    apply mul_left_cancel₀ hd.ne'
    linear_combination a * f.onBD + eq
  have cp : a • ((p : ℂ) - 1) = t • ((1 - 2 * a * u) • (1 : ℂ)) := by
    rw [Complex.real_smul, Complex.real_smul, Complex.real_smul, mul_one,
      ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, pos]
  have ct : a • ((⟨p + t * u, t⟩ : ℂ) - 1) = t • (⟨1 - a * u, a⟩ : ℂ) := by
    apply Complex.ext <;> simp [Complex.real_smul]
    · linear_combination pos
    · ring
  simp only [EuclideanGeometry.angle, vsub_eq_sub, zero_sub]
  rw [← angle_smul_smul ha.ne' ((p : ℂ) - 1), cp, ct, angle_smul_smul nz,
    angle_smul_left_of_pos _ _ f.convex.1]
  have len : ‖(⟨a * u, a⟩ : ℂ) - 1‖ = ‖(⟨1 - a * u, a⟩ : ℂ)‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [angle, angle, len]
  simp [Complex.inner]

end Bariz.Turkey.JTST2022.P4
