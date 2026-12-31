module

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Akdeniz University Mathematical Olympiad 2011, High Schools 2 and 3, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1191397p5812756)

## Restatement

Let $ABC$ be an acute triangle with orthocenter $H$ and circumcenter $O$.
The perpendicular bisector of $AH$ meets $AB$ and $AC$ at $D$ and $E$,
respectively. Prove that $\angle ADE=\angle BDO$.

## Solution

Let $\beta=\angle ABC$. We have $\angle DAH=90^\circ-\beta=\angle OAC$.
Since $DA=DH$ and $OA=OC$, the triangles $ADH$ and $AOC$ are similar.
Consequently $AD/AH=AO/AC$ and $\angle DAO=\angle HAC$, so
$\triangle ADO\sim\triangle AHC$. Therefore
$$
\angle BDO=180^\circ-\angle ADO=180^\circ-\angle AHC=\beta.
$$
Since $DE\parallel BC$, we also have $\angle ADE=\beta$. $\square$

## Formalization

Normalize the altitude from $A$ to length $1$, with $A=(0,1)$,
$B=(-b,0)$ and $C=(c,0)$. Acuteness gives $b,c>0$ and $bc<1$.
We derive the center and bisector coordinates, then compare the angles
using scalar products.
-/

namespace Bariz.Turkey.Akdeniz2011.P2_3_5

open scoped RealInnerProductSpace
open InnerProductGeometry

@[expose] public def A : ℂ := ⟨0, 1⟩
@[expose] public noncomputable def B (b : ℝ) : ℂ := ⟨-b, 0⟩
@[expose] public def C (c : ℝ) : ℂ := ⟨c, 0⟩

/-- The altitudes from A,B, the circumcenter and the intersections
of the perpendicular bisector with the two sidelines. -/
public structure Figure (b c : ℝ) (H O D E : ℂ) : Prop where
  positive : 0 < b ∧ 0 < c
  acute : b * c < 1
  altitudeA : H.re = 0
  altitudeB : ⟪H - B b, C c - A⟫ = 0
  radiusB : ‖O - A‖ = ‖O - B b‖
  radiusC : ‖O - A‖ = ‖O - C c‖
  onAB : D.re = b * (D.im - 1)
  onAC : E.re = c * (1 - E.im)
  bisectorD : ‖D - A‖ = ‖D - H‖
  bisectorE : ‖E - A‖ = ‖E - H‖

variable {b c : ℝ} {H O D E : ℂ}

lemma bisector_height (h : Figure b c H O D E) {X : ℂ} (onLine : ‖X - A‖ = ‖X - H‖) :
    X.im = (1 + b * c) / 2 := by
  have hy : H.im = b * c := by
    have e := h.altitudeB
    simp [Complex.inner, A, B, C, h.altitudeA] at e
    linarith
  have e := congrArg (fun x : ℝ => x ^ 2) onLine
  simp [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, A, h.altitudeA, hy] at e
  apply mul_left_cancel₀ (sub_ne_zero.mpr h.acute.ne)
  linarith

lemma circumcenter (h : Figure b c H O D E) :
    O.re = (c - b) / 2 ∧ O.im = (1 - b * c) / 2 := by
  have e := congrArg (fun x : ℝ => x ^ 2) h.radiusB
  have f := congrArg (fun x : ℝ => x ^ 2) h.radiusC
  simp [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, A, B, C] at e f
  have nz := (add_pos h.positive.1 h.positive.2).ne'
  constructor
  · apply mul_left_cancel₀ nz
    linarith
  · apply mul_left_cancel₀ nz
    linear_combination -c / 2 * e - b / 2 * f

lemma directions (b : ℝ) :
    angle (⟨b, 1⟩ : ℂ) 1 = angle (-(⟨b, 1⟩ : ℂ)) ⟨1 - b ^ 2, -2 * b⟩ := by
  have len : ‖(⟨1 - b ^ 2, -2 * b⟩ : ℂ)‖ = 1 + b ^ 2 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    dsimp
    ring
  have dot : ⟪-(⟨b, 1⟩ : ℂ), (⟨1 - b ^ 2, -2 * b⟩ : ℂ)⟫ = b * (1 + b ^ 2) := by
    rw [Complex.inner]
    simp
    ring
  have pos : 1 + b ^ 2 ≠ 0 := by positivity
  rw [angle, angle, dot, norm_neg, len, norm_one, mul_one, mul_div_mul_right _ _ pos]
  simp [Complex.inner]

public theorem solution (h : Figure b c H O D E) :
    EuclideanGeometry.angle A D E = EuclideanGeometry.angle (B b) D O := by
  have d := bisector_height h h.bisectorD
  have e := bisector_height h h.bisectorE
  obtain ⟨u, v⟩ := circumcenter h
  have ad : A - D = ((1 - b * c) / 2) • (⟨b, 1⟩ : ℂ) := by
    apply Complex.ext <;> simp [A, h.onAB, d] <;> ring
  have de : E - D = ((b + c) * (1 - b * c) / 2) • (1 : ℂ) := by
    apply Complex.ext <;> simp [h.onAC, h.onAB, d, e]
    ring
  have db : B b - D = ((1 + b * c) / 2) • (-(⟨b, 1⟩ : ℂ)) := by
    apply Complex.ext <;> simp [B, h.onAB, d]
    ring
  have do' : O - D = (c / 2) • (⟨1 - b ^ 2, -2 * b⟩ : ℂ) := by
    apply Complex.ext <;> simp [u, v, h.onAB, d] <;> ring
  obtain ⟨hb, hc⟩ := h.positive
  have pos := sub_pos.mpr h.acute
  simp only [EuclideanGeometry.angle, vsub_eq_sub, ad, de, db, do']
  rw [angle_smul_left_of_pos _ _ (by positivity), angle_smul_right_of_pos _ _ (by positivity),
    angle_smul_left_of_pos _ _ (by positivity), angle_smul_right_of_pos _ _ (by positivity)]
  exact directions b

end Bariz.Turkey.Akdeniz2011.P2_3_5
