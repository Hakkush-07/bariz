module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Incenter.Basic
public import Mathlib.Geometry.Euclidean.MongePoint

import Mathlib.Geometry.Euclidean.Angle.Incenter
import Mathlib.Geometry.Euclidean.PerpBisector
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# IGMO 2023, Round 2, Problem 3

Proposed by Hakan Karakuş.
[Problem on AoPS](https://artofproblemsolving.com/community/c6h3218312p29446310) ·
[Author's solution](https://hakan-karakus.com/problems#2023-igmo-p3)

Let $ABC$ be a scalene triangle with circumcenter $O$, orthocenter $H$ and
excenters $J_A,J_B,J_C$. The lines $OJ_A,OJ_B,OJ_C$ meet $BC,CA,AB$ at
$X,Y,Z$, respectively. Prove that $AX,BY,CZ$ and the Euler line $OH$ are concurrent.

## Solution

Write $R,r$ for the circumradius and inradius. Choose $T$ on $OH$ by
$$
T = O + \frac{R}{3R+2r}(H-O).
$$
Since $H-O=3(G-O)$ for the centroid $G$, this gives $TG/TO=2r/(3R)$.

We show that $T$ lies on $AX$. Take $A$ as the origin and let $M$ be the
midpoint of $BC$. Euler's identity $H-O=(A-O)+(B-O)+(C-O)$ gives
$$
(3R+2r)T=2RM+2rO.
$$

Let $I$ be the incenter, $J=J_A$, and $r_A$ the corresponding exradius.
Measuring distances to $AB$ along the angle bisector gives $r_A I=rJ$.
The midpoint $K$ of the arc $BC$ opposite $A$ satisfies $KI=KB=KC=KJ$,
so it is also the midpoint of $IJ$.

Measure signed heights above $BC$ toward $A$, with unit normal $n$.
The heights of $I,J,K$ are $r,-r_A,(r-r_A)/2$, respectively.
Since $r_A>r$, the point $K$ lies below $BC$. Thus $O-K=Rn$. Writing $d$
for the height of $O$, we have
$$
d=R+\frac{r-r_A}{2},\qquad O-M=dn,\qquad (d+r_A)X=r_AO+dJ.
$$
The last equality follows by taking heights along $OJ$.

Now eliminate $n$ and use $2K=I+J$ to obtain
$$
\begin{aligned}
(3R+2r)T &= 2(R+r)O-2d(O-K)\\
         &= (r_A+r)O+d(I+J)\\
         &= \frac{r_A+r}{r_A}(r_AO+dJ)
          = \frac{(r_A+r)(d+r_A)}{r_A}X.
\end{aligned}
$$
Therefore $T$ lies on $AX$. The same point works cyclically for $BY$ and $CZ$.

Only the distance ratio needs $O\ne H$. The vector argument also works for
isosceles triangles. In the equilateral case $O=H=T$, and the affine span
of $O$ and $H$ is the singleton containing their common center.
-/

open EuclideanGeometry
open scoped Affine EuclideanSpace RealInnerProductSpace

namespace Bariz.International.IGMO2023.Round2.P3

public abbrev Point := EuclideanSpace ℝ (Fin 2)

-- The indices i, j, k stand for A, B, C in any order.
variable (t : Affine.Triangle ℝ Point) {i j k : Fin 3}

/-- Reversing the sign of the inverse altitude at A decreases the sum of
the inverse altitudes, taking it from 1/r to 1/r_A. -/
lemma inradius_lt_exradius (i : Fin 3) : t.inradius < t.exradius {i} := by
  have pos := t.sum_excenterWeightsUnnorm_empty_pos
  have posA := t.sum_excenterWeightsUnnorm_singleton_pos i
  rw [t.inradius_eq_abs_inv_sum, t.exradius_eq_abs_inv_sum, abs_of_pos (inv_pos.mpr pos),
    abs_of_pos (inv_pos.mpr posA), inv_lt_inv₀ pos posA]
  apply Finset.sum_lt_sum
  · intro j _
    by_cases h : j = i
    · subst j
      simp [Affine.Simplex.excenterWeightsUnnorm, (t.height_pos i).le]
    · simp [Affine.Simplex.excenterWeightsUnnorm, h]
  · exact ⟨i, Finset.mem_univ _, by simp [Affine.Simplex.excenterWeightsUnnorm, t.height_pos]⟩

/-- On the internal bisector at A, AI : AJ_A = r : r_A. In barycentric
coordinates the coefficients at B and C scale by the ratio of the radii. -/
lemma bisector_ratio (i : Fin 3) :
    t.exradius {i} • (t.incenter - t.points i) =
      t.inradius • (t.excenter {i} - t.points i) := by
  rw [t.incenter_eq_affineCombination, t.excenter_eq_affineCombination, ← vsub_eq_sub,
    ← vsub_eq_sub _ (t.points i)]
  rw [← Finset.sum_smul_vsub_const_eq_affineCombination_vsub _ _ _ _
      t.excenterExists_empty.sum_excenterWeights_eq_one,
    ← Finset.sum_smul_vsub_const_eq_affineCombination_vsub _ _ _ _
      (t.excenterExists {i}).sum_excenterWeights_eq_one, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : j = i
  · simp [h]
  rw [t.inradius_eq_abs_inv_sum, t.exradius_eq_abs_inv_sum,
    abs_of_pos (inv_pos.mpr t.sum_excenterWeightsUnnorm_empty_pos),
    abs_of_pos (inv_pos.mpr (t.sum_excenterWeightsUnnorm_singleton_pos i))]
  have same : t.excenterWeightsUnnorm {i} j = t.excenterWeightsUnnorm ∅ j := by
    simp [Affine.Simplex.excenterWeightsUnnorm, h]
  simp only [Affine.Simplex.excenterWeights, Pi.smul_apply, smul_eq_mul, same, smul_smul]
  rw [mul_left_comm]

lemma on_line {A B P : Point} :
    P ∈ line[ℝ, A, B] ↔ ∃ u : ℝ, P - A = u • (B - A) := by
  simp only [mem_affineSpan_pair_iff_exists_lineMap_eq, AffineMap.lineMap_apply,
    vsub_eq_sub, vadd_eq_add, sub_eq_iff_eq_add]
  exact exists_congr fun _ => eq_comm

/-- A point on IJ equidistant from I and J is their midpoint. -/
lemma equidistant_midpoint {I J K : Point} (ne : I ≠ J) (h : K ∈ line[ℝ, I, J])
    (eq : dist K I = dist K J) : K = midpoint ℝ I J := by
  obtain ⟨u, hu⟩ := on_line.mp h
  have dot := AffineSubspace.mem_perpBisector_iff_inner_eq.mp
    (AffineSubspace.mem_perpBisector_iff_dist_eq.mpr eq)
  rw [vsub_eq_sub, vsub_eq_sub, hu, real_inner_smul_left, real_inner_self_eq_norm_sq,
    ← dist_eq_norm, dist_comm J I] at dot
  have half : u = (2 : ℝ)⁻¹ := by
    apply mul_right_cancel₀ (pow_ne_zero 2 (dist_ne_zero.mpr ne))
    rw [dot, div_eq_inv_mul]
  apply sub_left_injective (b := I)
  dsimp only
  rw [hu, half, midpoint_sub_left, invOf_eq_inv]

/-- The midpoint K of the arc BC opposite A is also the midpoint of IJ_A. -/
lemma pole_midpoint (ij : i ≠ j) :
    t.southPole i = midpoint ℝ t.incenter (t.excenter {i}) := by
  have onAJ : t.incenter ∈ line[ℝ, t.points i, t.excenter {i}] := by
    refine on_line.mpr ⟨(t.exradius {i})⁻¹ * t.inradius, ?_⟩
    rw [mul_smul, ← bisector_ratio t i, inv_smul_smul₀ (t.exradius_singleton_pos i).ne']
  have ne := (t.excenter_singleton_ne_incenter i).symm
  apply equidistant_midpoint ne
  · rw [affineSpan_pair_eq_of_left_mem_of_ne onAJ ne, ← t.nsPole_singleton_self i]
    exact t.nsPole_mem_affineSpan_pair _ _
  · exact (t.dist_southPole_point_eq_dist_southPole_incenter ij).symm.trans
      (t.dist_southPole_point_eq_dist_southPole_excenter ij)

/-- Unit normal to BC directed toward A. -/
noncomputable def normal (i : Fin 3) : Point :=
  NormedSpace.normalize (t.points i - t.altitudeFoot i)

lemma norm_normal (i : Fin 3) : ‖normal t i‖ = 1 :=
  NormedSpace.norm_normalize (sub_ne_zero.mpr (t.ne_altitudeFoot i))

lemma normal_inner (i : Fin 3) (P Q : Point) :
    ⟪normal t i, P - Q⟫ = t.signedInfDist i P - t.signedInfDist i Q := by
  simp only [Affine.Simplex.signedInfDist, AffineSubspace.signedInfDist_def,
    signedDist_apply_apply, vsub_eq_sub, ← inner_sub_right, sub_sub_sub_cancel_right]
  simp [normal, Affine.Simplex.altitudeFoot, Affine.Simplex.orthogonalProjectionSpan]

lemma excenter_height (i : Fin 3) :
    t.signedInfDist i (t.excenter {i}) = -t.exradius {i} := by
  rw [(t.excenterExists {i}).signedInfDist_excenter_eq_mul_sum_inv, t.exradius_eq_abs_inv_sum,
    abs_of_pos (inv_pos.mpr (t.sum_excenterWeightsUnnorm_singleton_pos i))]
  simp

lemma pole_height (ij : i ≠ j) :
    t.signedInfDist i (t.southPole i) = (t.inradius - t.exradius {i}) / 2 := by
  rw [pole_midpoint t ij, ← ContinuousAffineMap.coe_toAffineMap, AffineMap.map_midpoint,
    ContinuousAffineMap.coe_toAffineMap, t.signedInfDist_incenter, excenter_height,
    midpoint_eq_smul_add, invOf_eq_inv, smul_eq_mul]
  ring

/-- On the perpendicular bisector of BC, signed height measures displacement
along the unit normal. -/
lemma bisector_vector (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) {P Q : Point}
    (hp : dist P (t.points j) = dist P (t.points k))
    (hq : dist Q (t.points j) = dist Q (t.points k)) :
    P - Q = (t.signedInfDist i P - t.signedInfDist i Q) • normal t i := by
  have perp : ⟪t.points k - t.points j, P - Q⟫ = 0 := by
    rw [real_inner_comm]
    rw [dist_comm P, dist_comm P (t.points k)] at hp
    rw [dist_comm Q, dist_comm Q (t.points k)] at hq
    exact inner_vsub_vsub_of_dist_eq_of_dist_eq hq hp
  have side : ⟪t.points k - t.points j, normal t i⟫ = 0 := by
    rw [real_inner_comm, normal_inner, t.signedInfDist_apply_of_ne ik.symm,
      t.signedInfDist_apply_of_ne ij.symm, sub_self]
  have hn : normal t i ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_normal]; exact one_ne_zero)
  obtain ⟨u, hu⟩ := Submodule.mem_span_singleton.mp
    (Submodule.mem_span_singleton_of_inner_eq_zero_of_inner_eq_zero
      (sub_ne_zero.mpr (t.independent.injective.ne jk.symm)) hn perp side)
  rw [← normal_inner, ← hu, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_normal,
    one_pow, mul_one]

lemma center_equidistant (j k : Fin 3) :
    dist t.circumcenter (t.points j) = dist t.circumcenter (t.points k) := by
  rw [t.dist_circumcenter_eq_circumradius', t.dist_circumcenter_eq_circumradius']

lemma center_to_midpoint (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    t.circumcenter - midpoint ℝ (t.points j) (t.points k) =
      t.signedInfDist i t.circumcenter • normal t i := by
  have eq := AffineSubspace.mem_perpBisector_iff_dist_eq.mp
    (AffineSubspace.midpoint_mem_perpBisector (t.points j) (t.points k))
  rw [bisector_vector t ij ik jk (center_equidistant t j k) eq,
    ← ContinuousAffineMap.coe_toAffineMap, AffineMap.map_midpoint,
    ContinuousAffineMap.coe_toAffineMap, t.signedInfDist_apply_of_ne ij.symm,
    t.signedInfDist_apply_of_ne ik.symm, midpoint_self, sub_zero]

/-- The signed height of O is R + (r − r_A)/2, even if O is outside ABC. -/
lemma center_position (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    t.circumcenter - t.southPole i = t.circumradius • normal t i ∧
      t.signedInfDist i t.circumcenter = t.circumradius + (t.inradius - t.exradius {i}) / 2 := by
  let K := t.southPole i
  have kb : dist K (t.points j) = dist K (t.points k) :=
    (t.dist_southPole_point_eq_dist_southPole_incenter ij).trans
      (t.dist_southPole_point_eq_dist_southPole_incenter ik).symm
  have ok := bisector_vector t ij ik jk (center_equidistant t j k) kb
  have radius : dist t.circumcenter K = t.circumradius := by
    rw [dist_comm]
    exact mem_sphere.mp (t.southPole_mem_circumsphere i)
  -- K is below BC. The dot product of KO with KB fixes the sign of KO.
  have below : t.signedInfDist i K < 0 := by
    rw [show t.signedInfDist i K = _ from pole_height t ij]
    linarith only [inradius_lt_exradius t i]
  have sign : 0 ≤ t.signedInfDist i t.circumcenter - t.signedInfDist i K := by
    have h := AffineSubspace.mem_perpBisector_iff_inner_eq.mp
      (AffineSubspace.mem_perpBisector_iff_dist_eq.mpr
        (radius.trans (t.dist_circumcenter_eq_circumradius' j).symm))
    rw [vsub_eq_sub, vsub_eq_sub, ok, real_inner_smul_left, normal_inner,
      t.signedInfDist_apply_of_ne ij.symm, zero_sub] at h
    exact nonneg_of_mul_nonneg_left (h.symm ▸ by positivity) (neg_pos.mpr below)
  rw [dist_eq_norm, ok, norm_smul, norm_normal, mul_one, Real.norm_eq_abs,
    abs_of_nonneg sign] at radius
  rw [radius] at ok
  rw [← pole_height t ij]
  exact ⟨ok, sub_eq_iff_eq_add.mp radius⟩

lemma side_height (ij : i ≠ j) (ik : i ≠ k) {X : Point}
    (hx : X ∈ line[ℝ, t.points j, t.points k]) : t.signedInfDist i X = 0 := by
  obtain ⟨u, hu⟩ := on_line.mp hx
  have h := normal_inner t i X (t.points j)
  rw [hu, real_inner_smul_right, normal_inner, t.signedInfDist_apply_of_ne ij.symm,
    t.signedInfDist_apply_of_ne ik.symm, sub_zero, mul_zero, sub_zero] at h
  exact h.symm

/-- The heights d and −r_A at O and J_A determine their line's intersection X with BC. -/
lemma intersection_vector (ij : i ≠ j) (ik : i ≠ k) {X : Point}
    (hx : X ∈ line[ℝ, t.points j, t.points k])
    (ho : X ∈ line[ℝ, t.circumcenter, t.excenter {i}]) :
    let d := t.signedInfDist i t.circumcenter
    (d + t.exradius {i}) • (X - t.points i) =
      t.exradius {i} • (t.circumcenter - t.points i) + d • (t.excenter {i} - t.points i) := by
  intro d
  obtain ⟨u, hu⟩ := on_line.mp ho
  have ratio : (d + t.exradius {i}) * u = d := by
    have h := normal_inner t i X t.circumcenter
    rw [hu, real_inner_smul_right, normal_inner, excenter_height, side_height t ij ik hx] at h
    unfold d
    linarith only [h]
  calc
    _ = (d + t.exradius {i}) • (t.circumcenter - t.points i) +
        ((d + t.exradius {i}) * u) • (t.excenter {i} - t.circumcenter) := by
      rw [mul_smul, ← hu]
      module
    _ = _ := by rw [ratio]; module

/-- Eliminate the normal vector using O − M = d n and O − K = R n, then replace
K by the midpoint of IJ. All vectors here have origin A. -/
lemma combine_vectors {M O I J K X n : Point} {R r rA d : ℝ}
    (om : O - M = d • n) (ok : O - K = R • n)
    (height : d = R + (r - rA) / 2) (mid : K = midpoint ℝ I J)
    (ratio : rA • I = r • J) (cut : (d + rA) • X = rA • O + d • J) :
    rA • ((2 * R) • M + (2 * r) • O) = ((rA + r) * (d + rA)) • X := by
  have step : (2 * R) • M + (2 * r) • O = (rA + r) • O + d • J + d • I := by
    calc
      _ = (2 * (R + r)) • O - (2 * d) • (O - K) := by
        rw [show M = O - d • n by rw [← om, sub_sub_cancel], ok]
        module
      _ = _ := by
        rw [mid, midpoint_eq_smul_add, invOf_eq_inv, height]
        module
  rw [step, smul_add, smul_comm rA d I, ratio, mul_smul, cut]
  module

/-- Move the fraction R/(3R + 2r) of the way from O to H. -/
@[expose] public noncomputable def concurrencePoint : Point :=
  AffineMap.lineMap t.circumcenter t.orthocenter
    (t.circumradius / (3 * t.circumradius + 2 * t.inradius))

/-- Euler's vector identity OH = OA + OB + OC, grouping B and C. -/
lemma euler_vector (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    t.orthocenter - t.circumcenter = t.points i - t.circumcenter +
      (2 : ℝ) • (midpoint ℝ (t.points j) (t.points k) - t.circumcenter) := by
  have indices : (Finset.univ : Finset (Fin 3)) = {i, j, k} := by
    revert i j k
    decide
  have euler := t.orthocenter_vsub_circumcenter_eq_sum_vsub
  rw [indices, Finset.sum_insert (by simp [ij, ik]), Finset.sum_insert (by simp [jk]),
    Finset.sum_singleton] at euler
  simp only [vsub_eq_sub] at euler
  rw [euler, midpoint_eq_smul_add, invOf_eq_inv]
  module

/-- With A as origin, (3R + 2r) T = 2R M + 2r O, where M is the midpoint of BC. -/
lemma point_vector (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    (3 * t.circumradius + 2 * t.inradius) • (concurrencePoint t - t.points i) =
      (2 * t.circumradius) • (midpoint ℝ (t.points j) (t.points k) - t.points i) +
      (2 * t.inradius) • (t.circumcenter - t.points i) := by
  have pos := t.circumradius_pos
  have pos' := t.inradius_pos
  have ot : (3 * t.circumradius + 2 * t.inradius) • (concurrencePoint t - t.circumcenter) =
      t.circumradius • (t.orthocenter - t.circumcenter) := by
    rw [concurrencePoint, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_sub_cancel_right,
      smul_smul, mul_div_cancel₀ _ (by positivity)]
  rw [← sub_add_sub_cancel (concurrencePoint t) t.circumcenter (t.points i),
    smul_add, ot, euler_vector t ij ik jk]
  module

/-- A single argument works for each choice of the vertex A. -/
public theorem on_cevian (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) {X : Point}
    (hx : X ∈ line[ℝ, t.points j, t.points k])
    (ho : X ∈ line[ℝ, t.circumcenter, t.excenter {i}]) :
    concurrencePoint t ∈ line[ℝ, t.points i, X] := by
  let rA := t.exradius {i}
  let d := t.signedInfDist i t.circumcenter
  have pos : 0 < rA := t.exradius_singleton_pos i
  have hr := t.inradius_pos
  have hR := t.circumradius_pos
  have ⟨ok, height⟩ := center_position t ij ik jk
  apply on_line.mpr
  refine ⟨(rA + t.inradius) * (d + rA) / (rA * (3 * t.circumradius + 2 * t.inradius)), ?_⟩
  rw [div_eq_inv_mul, mul_smul, eq_inv_smul_iff₀ (by positivity), mul_smul, point_vector t ij ik jk]
  refine combine_vectors (K := t.southPole i - t.points i) (n := normal t i)
    ?_ ?_ height ?_ (bisector_ratio t i) (intersection_vector t ij ik hx ho)
  · rw [sub_sub_sub_cancel_right, center_to_midpoint t ij ik jk]
  · rw [sub_sub_sub_cancel_right, ok]
  · rw [pole_midpoint t ij, midpoint_eq_smul_add, midpoint_eq_smul_add, invOf_eq_inv]
    module

/-- If O = H, Euler's identity puts A on the perpendicular bisector of BC. -/
lemma euler_line_nondegenerate
    (hne : dist (t.points 0) (t.points 1) ≠ dist (t.points 0) (t.points 2)) :
    t.circumcenter ≠ t.orthocenter := by
  intro eq
  let M := midpoint ℝ (t.points 1) (t.points 2)
  have h := euler_vector t (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
  rw [← eq, sub_self] at h
  have am : t.points 0 - M = (3 : ℝ) • (t.circumcenter - M) := by
    calc
      _ = (3 : ℝ) • (t.circumcenter - M) +
          (t.points 0 - t.circumcenter + (2 : ℝ) • (M - t.circumcenter)) := by module
      _ = _ := by rw [← h, add_zero]
  have om := AffineSubspace.mem_perpBisector_iff_inner_eq_zero.mp
    (AffineSubspace.mem_perpBisector_iff_dist_eq.mpr (center_equidistant t 1 2))
  rw [vsub_eq_sub] at om
  apply hne
  rw [← AffineSubspace.mem_perpBisector_iff_dist_eq,
    AffineSubspace.mem_perpBisector_iff_inner_eq_zero, vsub_eq_sub, am,
    real_inner_smul_left, om, mul_zero]

/-- The author's ratio TG/TO = 2r/(3R), valid whenever AB ≠ AC. -/
public theorem centroid_ratio
    (hne : dist (t.points 0) (t.points 1) ≠ dist (t.points 0) (t.points 2)) :
    dist (concurrencePoint t) t.centroid / dist (concurrencePoint t) t.circumcenter =
      2 * t.inradius / (3 * t.circumradius) := by
  have hR := t.circumradius_pos
  have hr := t.inradius_pos
  have oh := dist_pos.mpr (euler_line_nondegenerate t hne)
  have hg : t.centroid = AffineMap.lineMap t.circumcenter t.orthocenter (1 / 3 : ℝ) := by
    simp only [t.orthocenter_eq_smul_vsub_vadd_circumcenter, t.univ_centroid_eq,
      AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    module
  have lt : t.circumradius / (3 * t.circumradius + 2 * t.inradius) < 1 / 3 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  rw [concurrencePoint, hg, dist_lineMap_lineMap, dist_lineMap_left, Real.dist_eq,
    abs_of_neg (sub_neg.mpr lt), Real.norm_of_nonneg (by positivity)]
  field_simp
  ring

/-- The three cevians concur on the Euler line OH. -/
public theorem solution (X Y Z : Point)
    (hx : X ∈ line[ℝ, t.points 1, t.points 2])
    (hox : X ∈ line[ℝ, t.circumcenter, t.excenter {0}])
    (hy : Y ∈ line[ℝ, t.points 2, t.points 0])
    (hoy : Y ∈ line[ℝ, t.circumcenter, t.excenter {1}])
    (hz : Z ∈ line[ℝ, t.points 0, t.points 1])
    (hoz : Z ∈ line[ℝ, t.circumcenter, t.excenter {2}]) :
    ∃ T ∈ line[ℝ, t.circumcenter, t.orthocenter],
      T ∈ line[ℝ, t.points 0, X] ∧ T ∈ line[ℝ, t.points 1, Y] ∧ T ∈ line[ℝ, t.points 2, Z] :=
  ⟨concurrencePoint t, AffineMap.lineMap_mem_affineSpan_pair _ _ _,
    on_cevian t (by decide) (by decide) (by decide) hx hox,
    on_cevian t (by decide) (by decide) (by decide) hy hoy,
    on_cevian t (by decide) (by decide) (by decide) hz hoz⟩

end Bariz.International.IGMO2023.Round2.P3
