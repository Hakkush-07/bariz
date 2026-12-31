module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.RightAngle
import Mathlib.Analysis.InnerProductSpace.TwoDim
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Turkey JBMO Team Selection Test 2026, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3822395p37946472)

## Restatement

Triangle $ABC$ is right-angled at $A$. Points $P,Q$ satisfy
$$
\angle BPA=\angle BPC=90^\circ+\angle ABC,\qquad
\angle CQA=\angle CQB=90^\circ+\angle ACB.
$$
The lines $BP$ and $CQ$ meet at $R$. Prove that $BC=4AR$.

## Solution

Write $\beta=\angle ABC$. Let $h$ be the distance from $P$ to $AB$.
Computing the area of $ABP$ in two ways gives
$$
AB\cdot h=BP\cdot PA\cos\beta,\qquad h=BP\cdot PA/BC.
$$
On the other hand, projecting $\overrightarrow{AC}$ onto the line $PB$
using $\overrightarrow{AC}=\overrightarrow{PC}-\overrightarrow{PA}$ gives
an absolute length of $|PC-PA|\sin\beta$. Since $AC\perp AB$, that same
length is $AC\cdot h/BP=PA\sin\beta$. Thus $PC=2PA$.

The vectors $2\overrightarrow{PA}$ and $\overrightarrow{PC}$ now have equal
lengths and equal projections onto $PB$. They are distinct, since otherwise
$PA$ would be parallel to $AC$ and $\angle BPA$ could not be obtuse.
Their sum is therefore parallel to $PB$. Hence $BP$ contains $(2A+C)/3$
and also $(2A+B+C)/4$. By symmetry $CQ$ contains this last point too.

So $R$ is halfway from $A$ to the midpoint of $BC$. In a right triangle
that midpoint is at distance $BC/2$ from $A$, giving $AR=BC/4$. $\square$
-/

open EuclideanGeometry
open scoped Affine EuclideanSpace RealInnerProductSpace Module.Oriented.Arbitrary Real

namespace Bariz.Turkey.JTST2026.P6

public abbrev Point := EuclideanSpace ℝ (Fin 2)
variable {A B C P Q R : Point}

local notation "o₂" => (Module.Oriented.positiveOrientation : Orientation ℝ Point (Fin 2))

/-- The area of the parallelogram on u and x is unchanged on replacing x by
x-u. Taking x-u as base, a perpendicular vector v gives the height by projection. -/
lemma area_projection (u x v : Point) (ne : x - u ≠ 0) (h : ⟪x - u, v⟫ = 0) :
    ⟪u, v⟫ ^ 2 * ‖x - u‖ ^ 2 = ‖v‖ ^ 2 * (‖u‖ ^ 2 * ‖x‖ ^ 2 - ⟪u, x⟫ ^ 2) := by
  have hj : (o₂).rightAngleRotation (x - u) ≠ 0 :=
    (map_ne_zero_iff _ (o₂).rightAngleRotation.injective).mpr ne
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp
    (Submodule.mem_span_singleton_of_inner_eq_zero_of_inner_eq_zero ne hj h
      (by rw [real_inner_comm, Orientation.inner_rightAngleRotation_self]))
  rw [real_inner_smul_right, Orientation.inner_rightAngleRotation_right, norm_smul,
    LinearIsometryEquiv.norm_map, Real.norm_eq_abs]
  have area := (o₂).inner_sq_add_areaForm_sq u x
  simp [mul_pow, sq_abs]
  linear_combination r ^ 2 * ‖x - u‖ ^ 2 * area

/-- Take u = PB, x = PA, y = PC. The projections on PB and the area
of ABP force (PC - PA)² = PA². -/
lemma ratio {u x y : Point} {θ : ℝ}
    (sn : Real.sin θ ≠ 0) (hu : u ≠ 0) (hy : y ≠ 0) (hx : x - u ≠ 0)
    (right : ⟪x - u, y - x⟫ = 0)
    (a : ⟪u, x⟫ = -Real.sin θ * (‖u‖ * ‖x‖))
    (c : ⟪u, y⟫ = -Real.sin θ * (‖u‖ * ‖y‖))
    (s : Real.sin θ * ‖y - u‖ = ‖y - x‖)
    (b : Real.cos θ * ‖y - u‖ = ‖x - u‖) : ‖y‖ = 2 * ‖x‖ := by
  have area := area_projection u x (y - x) hx right
  have sq : ‖u‖ ^ 2 * ‖x‖ ^ 2 - ⟪u, x⟫ ^ 2 =
      Real.cos θ ^ 2 * ‖u‖ ^ 2 * ‖x‖ ^ 2 := by
    rw [a]
    linear_combination -‖u‖ ^ 2 * ‖x‖ ^ 2 * Real.sin_sq_add_cos_sq θ
  rw [sq, inner_sub_right, a, c, ← s, ← b] at area
  have prod : ‖u‖ ^ 2 * ‖x - u‖ ^ 2 * Real.sin θ ^ 2 *
      ‖y‖ * (‖y‖ - 2 * ‖x‖) = 0 := by
    rw [← b]
    linear_combination area
  have nz : ‖u‖ ^ 2 * ‖x - u‖ ^ 2 * Real.sin θ ^ 2 * ‖y‖ ≠ 0 := by
    have := norm_ne_zero_iff.mpr hu
    have := norm_ne_zero_iff.mpr hx
    have := norm_ne_zero_iff.mpr hy
    positivity
  exact sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left nz)

/-- The equal-length vectors 2PA and PC have equal projections on PB, so
their sum is parallel to PB. -/
lemma bisector {u x y : Point} {θ : ℝ} (sn : 0 < Real.sin θ)
    (hu : u ≠ 0) (hx : x ≠ 0) (right : ⟪x - u, y - x⟫ = 0)
    (a : ⟪u, x⟫ = -Real.sin θ * (‖u‖ * ‖x‖))
    (c : ⟪u, y⟫ = -Real.sin θ * (‖u‖ * ‖y‖))
    (eq : ‖y‖ = 2 * ‖x‖) : ∃ r : ℝ, r • u = (2 : ℝ) • x + y := by
  have ne : (2 : ℝ) • x - y ≠ 0 := by
    intro e
    rw [← sub_eq_zero.mp e, two_smul, add_sub_cancel_right, inner_sub_left,
      real_inner_self_eq_norm_sq, a] at right
    have := norm_pos_iff.mpr hx
    have := norm_pos_iff.mpr hu
    have pos : 0 < Real.sin θ * (‖u‖ * ‖x‖) := by positivity
    linarith [sq_nonneg ‖x‖]
  apply Submodule.mem_span_singleton.mp
  apply Submodule.mem_span_singleton_of_inner_eq_zero_of_inner_eq_zero ne hu
  · rw [inner_sub_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
      real_inner_comm y, eq]
    ring
  · rw [real_inner_comm, inner_sub_right, real_inner_smul_right, a, c, eq]
    ring

lemma dot {θ : ℝ} (h : ∠ B P A = π / 2 + θ) :
    ⟪B - P, A - P⟫ = -Real.sin θ * (‖B - P‖ * ‖A - P‖) := by
  rw [← InnerProductGeometry.cos_angle_mul_norm_mul_norm, ← vsub_eq_sub, ← vsub_eq_sub,
    ← EuclideanGeometry.angle, h, Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two,
    zero_mul, one_mul, zero_sub]

/-- BP passes through the midpoint of the median from A. -/
lemma median (ab : A ≠ B) (ac : A ≠ C) (right : ∠ B A C = π / 2)
    (p₁ : ∠ B P A = π / 2 + ∠ A B C) (p₂ : ∠ B P C = π / 2 + ∠ A B C) :
    (1 / 4 : ℝ) • (A + A + (B + C)) ∈ line[ℝ, B, P] := by
  have rev : ∠ C A B = π / 2 := by rwa [EuclideanGeometry.angle_comm]
  have s := sin_angle_mul_dist_of_angle_eq_pi_div_two rev
  have b := cos_angle_mul_dist_of_angle_eq_pi_div_two rev
  rw [dist_comm B A] at b
  have sn := pos_of_mul_pos_left (s.symm ▸ dist_pos.mpr ac.symm) dist_nonneg
  have ne : π / 2 + ∠ A B C ≠ π / 2 := by
    intro h
    have eq : ∠ A B C = 0 := by linarith
    rw [eq, Real.sin_zero] at sn
    exact lt_irrefl _ sn
  have bp : B ≠ P := by
    rintro rfl
    exact ne (p₁.symm.trans (angle_self_left _ _))
  have ap : A ≠ P := by
    rintro rfl
    rw [EuclideanGeometry.angle_comm, angle_self_left] at p₁
    exact ne p₁.symm
  have cp : C ≠ P := by
    rintro rfl
    rw [EuclideanGeometry.angle_comm, angle_self_left] at p₂
    exact ne p₂.symm
  have ortho : ⟪A - P - (B - P), C - P - (A - P)⟫ = 0 := by
    rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right, ← neg_sub B A, inner_neg_left]
    rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two,
      vsub_eq_sub, vsub_eq_sub] at right
    rw [right, neg_zero]
  have eq := ratio sn.ne' (sub_ne_zero.mpr bp) (sub_ne_zero.mpr cp)
    (by rw [sub_sub_sub_cancel_right]; exact sub_ne_zero.mpr ab) ortho (dot p₁) (dot p₂)
    (by rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]; simpa [dist_eq_norm] using s)
    (by rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]; simpa [dist_eq_norm] using b)
  obtain ⟨r, hr⟩ := bisector sn (sub_ne_zero.mpr bp) (sub_ne_zero.mpr ap)
    ortho (dot p₁) (dot p₂) eq
  rw [← vsub_vadd ((1 / 4 : ℝ) • (A + A + (B + C))) P, vadd_right_mem_affineSpan_pair]
  refine ⟨(r + 1) / 4, ?_⟩
  rw [vsub_eq_sub, vsub_eq_sub, show (r + 1) / 4 = (1 / 4) * r + 1 / 4 by ring,
    add_smul, mul_smul, hr]
  module

public theorem solution (ab : A ≠ B) (ac : A ≠ C) (right : ∠ B A C = π / 2)
    (p₁ : ∠ B P A = π / 2 + ∠ A B C) (p₂ : ∠ B P C = π / 2 + ∠ A B C)
    (q₁ : ∠ C Q A = π / 2 + ∠ A C B) (q₂ : ∠ C Q B = π / 2 + ∠ A C B)
    (intersection : ∀ X, X ∈ line[ℝ, B, P] ∧ X ∈ line[ℝ, C, Q] ↔ X = R) :
    dist B C = 4 * dist A R := by
  have hp := median ab ac right p₁ p₂
  have hq := median ac ab (by rwa [EuclideanGeometry.angle_comm]) q₁ q₂
  rw [add_comm C B] at hq
  rw [← (intersection _).mp ⟨hp, hq⟩, dist_eq_norm, dist_eq_norm,
    show A - (1 / 4 : ℝ) • (A + A + (B + C)) =
      -(1 / 4 : ℝ) • (B - A + (C - A)) by module,
    norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by norm_num),
    ← sub_sub_sub_cancel_right B C A]
  rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two,
    vsub_eq_sub, vsub_eq_sub] at right
  have eq : ‖B - A - (C - A)‖ = ‖B - A + (C - A)‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_add_sq_real, norm_sub_sq_real, right]
    ring
  rw [eq]
  ring

end Bariz.Turkey.JTST2026.P6
