module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.Geometry.Euclidean.Sphere.Basic

import Mathlib.Geometry.Euclidean.Angle.Sphere
import Mathlib.Geometry.Euclidean.Sphere.Power
import Mathlib.Tactic.LinearCombination

/-!
# Turkey JBMO Team Selection Test 2024, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3318985p30687381)

## Restatement

In an acute triangle $ABC$ with $AB\ne AC$, let $P$ be the midpoint of
$BC$ and $K$ the foot of the altitude from $A$. Choose $D$ on the
segment $AP$ so that $\angle BDC=90^\circ$. The circle $(ADK)$ meets
$BC$ again at $E$, and $AE$ meets $(ABC)$ again at $F$. Prove that
$\angle AFD=90^\circ$.

## Solution

Since $\angle AKE=90^\circ$, $AE$ is a diameter of $(ADK)$. Thus
$ED\perp AD$. The circles with diameters $BC$ and $AD$ both pass through $D$,
and their centers lie on $AD$. Hence $ED$ is a common tangent at $D$.

The power of $E$ with respect to each of these circles is $ED^2$. As $E$
lies on the common chord line $BC$ of $(ABC)$ and the first circle, its
power with respect to $(ABC)$ is also $ED^2$. Therefore $A$ and $E$ have
equal powers with respect to $(ABC)$ and the circle with diameter $AD$.
The same holds for $F$ on $AE$. Since $F$ lies on $(ABC)$, it also lies
on the circle with diameter $AD$, as desired. $\square$
-/

open EuclideanGeometry Real
open scoped Affine RealInnerProductSpace

namespace Bariz.Turkey.JTST2024.P1

public abbrev Point := EuclideanSpace ℝ (Fin 2)

variable {A B C D E F K P : Point} {s t : Sphere Point}

/-- The difference of two powers is affine, so agreement extends along a line. -/
lemma radical_axis (ha : s.power A = t.power A) (hb : s.power B = t.power B)
    (hx : C ∈ line[ℝ, A, B]) : s.power C = t.power C := by
  obtain ⟨r, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hx
  simp only [Sphere.power, dist_eq_norm, norm_sub_sq_real, AffineMap.lineMap_apply_module,
    inner_add_left, real_inner_smul_left] at ha hb ⊢
  linear_combination (1 - r) * ha + r * hb

lemma zero_power (ha : A ∈ s) : s.power A = 0 :=
  (Sphere.power_eq_zero_iff_mem_sphere (Sphere.radius_nonneg_of_mem ha)).mpr ha

/-- Both circles through D with centers on AD have the same power at E. -/
lemma tangent_power (hd : D ∈ s) (center : s.center ∈ line[ℝ, A, D])
    (right : ∠ A D E = π / 2) : s.power E = dist E D ^ 2 := by
  rw [Set.pair_comm] at center
  obtain ⟨r, eq⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp center
  have angle : ∠ E D s.center = π / 2 := by
    rw [angle_comm] at right
    rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two,
      vsub_eq_sub, vsub_eq_sub] at right ⊢
    rw [← eq, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_sub_cancel_right,
      real_inner_smul_right, right, mul_zero]
  have tan := Sphere.IsTangentAt_of_angle_eq_pi_div_two angle hd
  rw [Set.pair_comm] at tan
  exact tan.power_eq_dist_sq

/-- The proof only needs D on the line AP. The right angle at K records
the altitude, since E is the second point of the circle on BC. -/
public theorem solution (mid : P = midpoint ℝ B C)
    (onAP : D ∈ line[ℝ, A, P]) (da : D ≠ A) (right : ∠ B D C = π / 2)
    (ak : A ≠ K) (ke : K ≠ E) (foot : ∠ A K E = π / 2)
    (ha : A ∈ s) (hd : D ∈ s) (hk : K ∈ s) (he : E ∈ s)
    (onBC : E ∈ line[ℝ, B, C]) (onAE : F ∈ line[ℝ, A, E])
    (a : A ∈ t) (b : B ∈ t) (c : C ∈ t) (f : F ∈ t) : ∠ A F D = π / 2 := by
  let : Fact (Module.finrank ℝ Point = 2) := ⟨by simp [Point]⟩
  have ae := Sphere.isDiameter_of_angle_eq_pi_div_two ha hk he ak ke foot
  have perp := (Sphere.thales_theorem ae).mpr hd
  have bc := Sphere.isDiameter_ofDiameter B C
  have ad := Sphere.isDiameter_ofDiameter A D
  have dp : (Sphere.ofDiameter B C).center ∈ line[ℝ, A, D] := by
    rw [← bc.2, ← mid, affineSpan_pair_eq_of_right_mem_of_ne onAP da]
    exact right_mem_affineSpan_pair _ _ _
  have dm : (Sphere.ofDiameter A D).center ∈ line[ℝ, A, D] := by
    rw [← ad.2]
    exact (wbtw_midpoint ℝ A D).mem_affineSpan
  have power : t.power E = (Sphere.ofDiameter A D).power E := by
    calc
      _ = (Sphere.ofDiameter B C).power E :=
        radical_axis ((zero_power b).trans (zero_power bc.left_mem).symm)
          ((zero_power c).trans (zero_power bc.right_mem).symm) onBC
      _ = dist E D ^ 2 := tangent_power ((Sphere.thales_theorem bc).mp right) dp perp
      _ = _ := (tangent_power ad.right_mem dm perp).symm
  have eq := radical_axis ((zero_power a).trans (zero_power ad.left_mem).symm) power onAE
  apply (Sphere.thales_theorem ad).mpr
  exact (Sphere.power_eq_zero_iff_mem_sphere (Sphere.radius_nonneg_of_mem ad.left_mem)).mp
    (eq.symm.trans (zero_power f))

end Bariz.Turkey.JTST2024.P1
