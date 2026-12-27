module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Incenter.Basic
public import Mathlib.Geometry.Euclidean.Sphere.Power
public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Centroid

import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# IGMO Christmas Edition 2022, Problem 3

Proposed by Hakan Karakuş.
[Problem on AoPS](https://artofproblemsolving.com/community/c6h3218419p29446854) ·
[Author's solution](https://hakan-karakus.com/problems#2022-igmo-christmas-p3)

Let $ABC$ be a triangle with centroid $G$, incenter $I$ and excenters $J_A,J_B,J_C$.
Write $\omega$ for its incircle and $\omega_A,\omega_B,\omega_C$ for its excircles.
Let $X$ be the radical center of $\omega,\omega_B,\omega_C$, let $Y$ be that of
$\omega,\omega_A,\omega_C$, and let $Z$ be that of $\omega,\omega_A,\omega_B$.
Prove that $XJ_A$, $YJ_B$ and $ZJ_C$ are concurrent.

## Solution

We show that the homothety about $G$ with ratio $-1/2$ takes $J_A$ to $X$.

Let $\omega$ and $\omega_B$ touch $AC$ at $D$ and $E$, respectively.
Equal tangents from $B$ to the incircle give $BA-AD=BC-CD$.
For the excircle the contact points on $BA$ and $BC$ lie beyond $A$ and $C$,
so $BA+AE=BC+CE$. Since $AD+CD=AE+CE$, we get $AD=CE$ and $CD=AE$.

The powers of $A$ with respect to the two circles are $AD^2$ and $AE^2$.
At $C$ we get the same two values in reverse order. The difference of powers
is affine, so it vanishes at the midpoint $M$ of $AC$. The radical axis through
$M$ is perpendicular to $IJ_B$. Since $IJ_B$ and $BJ_A$ are the internal and
external bisectors at $B$, this axis is parallel to $BJ_A$.

Now let $P$ be the image of $J_A$ under our homothety. In vector notation,
$$
P=\frac{3G-J_A}{2}=\frac{A+B+C-J_A}{2},
\qquad P-M=\frac{B-J_A}{2}.
$$
Hence $P$ lies on this radical axis. Interchanging $B$ and $C$ puts $P$ on
the radical axis of $\omega$ and $\omega_C$ as well. Their directions are
distinct since $J_A$ lies off $BC$, so $P=X$.

Cyclically the same homothety sends $J_B$ to $Y$ and $J_C$ to $Z$.
Thus all three lines pass through $G$, which divides each segment in ratio $1:2$
starting from the radical center.
-/

open EuclideanGeometry
open scoped Affine EuclideanSpace RealInnerProductSpace

namespace Bariz.International.IGMOChristmas2022.P3

public abbrev Point := EuclideanSpace ℝ (Fin 2)

/-- A radical center has equal powers with respect to all three circles. -/
@[expose] public def RadicalCenter (σ τ υ : Sphere Point) (X : Point) : Prop :=
  σ.power X = τ.power X ∧ σ.power X = υ.power X

-- In the lemmas below, i, j, k label the vertices A, B, C in any order.
variable (t : Affine.Triangle ℝ Point) {i j k : Fin 3}

/-- The inward unit normal to the side opposite vertex i. -/
noncomputable def normal (i : Fin 3) : Point :=
  NormedSpace.normalize (t.points i - t.altitudeFoot i)

lemma norm_normal (i : Fin 3) : ‖normal t i‖ = 1 :=
  NormedSpace.norm_normalize (sub_ne_zero.mpr (t.ne_altitudeFoot i))

lemma normal_inner (i : Fin 3) (P Q : Point) :
    ⟪normal t i, P - Q⟫ = t.signedInfDist i P - t.signedInfDist i Q := by
  simp only [Affine.Simplex.signedInfDist, AffineSubspace.signedInfDist_def,
    signedDist_apply_apply, vsub_eq_sub, ← inner_sub_right, sub_sub_sub_cancel_right]
  simp [normal, Affine.Simplex.altitudeFoot, Affine.Simplex.orthogonalProjectionSpan]

/-- In the plane, two vectors perpendicular to the same nonzero vector are parallel. -/
lemma parallel_of_perp {v u w : Point} (hv : v ≠ 0) (hw : w ≠ 0)
    (hu : ⟪v, u⟫ = 0) (hp : ⟪v, w⟫ = 0) : ∃ r : ℝ, r • w = u :=
  Submodule.mem_span_singleton.mp
    (Submodule.mem_span_singleton_of_inner_eq_zero_of_inner_eq_zero hv hw hu hp)

/-- The internal and external bisectors at B are perpendicular.
For the two inward normals u and v, these bisectors have equations
(u − v) · (P − B) = 0 and (u + v) · (P − B) = 0. -/
lemma bisectors_perp (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    ⟪t.excenter {j} - t.incenter, t.excenter {i} - t.points j⟫ = 0 := by
  have internal : ⟪normal t i - normal t k, t.excenter {j} - t.incenter⟫ = 0 := by
    simp only [inner_sub_left, normal_inner, t.signedInfDist_incenter,
      (t.excenterExists {j}).signedInfDist_excenter_eq_mul_sum_inv]
    simp [ij, jk.symm]
  have external : ⟪normal t i + normal t k, t.excenter {i} - t.points j⟫ = 0 := by
    simp only [inner_add_left, normal_inner, t.signedInfDist_apply_of_ne ij.symm,
      t.signedInfDist_apply_of_ne jk, (t.excenterExists {i}).signedInfDist_excenter_eq_mul_sum_inv]
    simp [ik.symm]
  have perp : ⟪normal t i - normal t k, normal t i + normal t k⟫ = 0 := by
    rw [inner_sub_left, inner_add_right, inner_add_right, real_inner_comm (normal t i) (normal t k),
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_normal, norm_normal]
    ring
  -- Neither normal combination vanishes, as seen by taking its dot product with BA.
  have hi : ⟪normal t i, t.points i - t.points j⟫ = t.height i := by
    rw [normal_inner, t.signedInfDist_apply_of_ne ij.symm, sub_zero,
      t.signedInfDist_apply_self, ← dist_eq_norm_vsub]
    rfl
  have hk : ⟪normal t k, t.points i - t.points j⟫ = 0 := by
    rw [normal_inner, t.signedInfDist_apply_of_ne ik, t.signedInfDist_apply_of_ne jk, sub_zero]
  have diff_ne : normal t i - normal t k ≠ 0 := by
    intro h
    rw [sub_eq_zero.mp h, hk] at hi
    exact (t.height_pos i).ne hi
  have sum_ne : normal t i + normal t k ≠ 0 := by
    intro h
    rw [eq_neg_of_add_eq_zero_left h, inner_neg_left, hk, neg_zero] at hi
    exact (t.height_pos i).ne hi
  obtain ⟨r, hr⟩ := parallel_of_perp diff_ne sum_ne internal perp
  rw [← hr, real_inner_smul_left, external, mul_zero]

/-- Equal tangents from a vertex. The last index of each touchpoint specifies
the opposite side, while the empty set selects the incircle. -/
lemma equal_tangents (signs : Finset (Fin 3)) (ij : i ≠ j) (ik : i ≠ k) :
    dist (t.points i) (t.touchpoint signs j) = dist (t.points i) (t.touchpoint signs k) := by
  have tangent := (t.excenterExists signs).isTangentAt_touchpoint
  exact (tangent j).dist_eq_of_mem_of_mem (tangent k)
    (t.points_mem_affineSpan_faceOpposite.mpr ij) (t.points_mem_affineSpan_faceOpposite.mpr ik)

lemma split_side {A D C : Point} (h : Sbtw ℝ A D C) : dist A C = dist A D + dist C D := by
  rw [dist_comm C D, h.wbtw.dist_add_dist]

/-- If the incircle and B-excircle touch AC at D and E, then AD = CE. -/
lemma swap_lengths (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    dist (t.points i) (t.touchpoint ∅ j) = dist (t.points k) (t.touchpoint {j} j) := by
  have ac := split_side (t.sbtw_touchpoint_empty ij ik jk)
  have ba := split_side (t.sbtw_touchpoint_empty jk ij.symm ik.symm)
  have bc := split_side (t.sbtw_touchpoint_empty ij.symm jk ik)
  have base := split_side (t.sbtw_touchpoint_singleton ij ik jk)
  have left := (t.touchpoint_singleton_sbtw jk ij.symm ik.symm).symm.wbtw.dist_add_dist
  have right := (t.touchpoint_singleton_sbtw ij.symm jk ik).symm.wbtw.dist_add_dist
  linarith only [ac, ba, bc, base, left, right,
    equal_tangents t ∅ ij ik, equal_tangents t ∅ ij.symm jk, equal_tangents t ∅ ik.symm jk.symm,
    equal_tangents t {j} ij ik, equal_tangents t {j} ij.symm jk,
    equal_tangents t {j} ik.symm jk.symm]

lemma vertex_power (signs : Finset (Fin 3)) (ij : i ≠ j) :
    (t.exsphere signs).power (t.points i) = dist (t.points i) (t.touchpoint signs j) ^ 2 := by
  have h := ((t.excenterExists signs).isTangentAt_touchpoint j).dist_sq_eq_of_mem
    (t.points_mem_affineSpan_faceOpposite.mpr ij)
  rw [Sphere.power, h, add_sub_cancel_left]

lemma swap_powers (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    t.insphere.power (t.points i) = (t.exsphere {j}).power (t.points k) := by
  rw [← t.exsphere_empty, vertex_power t ∅ ij, vertex_power t {j} jk.symm,
    swap_lengths t ij ik jk]

/-- The difference of powers is affine, with gradient twice the vector
joining the two centers. -/
lemma power_difference (σ τ : Sphere Point) (P Q : Point) :
    (σ.power P - τ.power P) - (σ.power Q - τ.power Q) =
      2 * ⟪τ.center - σ.center, P - Q⟫ := by
  simp only [Sphere.power, dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_sub_left,
    inner_sub_right, real_inner_comm σ.center P, real_inner_comm σ.center Q,
    real_inner_comm τ.center P, real_inner_comm τ.center Q]
  ring

lemma midpoint_on_axis (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    let M := midpoint ℝ (t.points i) (t.points k)
    t.insphere.power M = (t.exsphere {j}).power M := by
  intro M
  have h := congrArg₂ (· + ·) (power_difference t.insphere (t.exsphere {j}) M (t.points i))
    (power_difference t.insphere (t.exsphere {j}) M (t.points k))
  have cancel : (M - t.points i) + (M - t.points k) = 0 := by
    dsimp only [M]
    rw [midpoint_sub_left, midpoint_sub_right, ← smul_add, sub_add_sub_cancel, sub_self, smul_zero]
  rw [← mul_add, ← inner_add_right, cancel, inner_zero_right, mul_zero] at h
  linarith only [h, swap_powers t ij ik jk, swap_powers t jk.symm ik.symm ij.symm]

/-- Once we know one point Q of a radical axis, its direction determines the rest. -/
lemma on_axis_iff (j : Fin 3) (P : Point) {Q : Point}
    (hQ : t.insphere.power Q = (t.exsphere {j}).power Q) :
    t.insphere.power P = (t.exsphere {j}).power P ↔
      ⟪t.excenter {j} - t.incenter, P - Q⟫ = 0 := by
  have h := power_difference t.insphere (t.exsphere {j}) P Q
  rw [hQ, sub_self, sub_zero, t.insphere_center, t.exsphere_center] at h
  rw [← sub_eq_zero, h, mul_eq_zero, or_iff_right two_ne_zero]

lemma centroid_formula (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    t.centroid = (1 / 3 : ℝ) • (t.points i + t.points j + t.points k) := by
  have indices : (Finset.univ : Finset (Fin 3)) = {i, j, k} := by
    revert i j k
    decide
  have h := t.centroid_vsub_eq (0 : Point)
  rw [indices, Finset.sum_insert (by simp [ij, ik]), Finset.sum_insert (by simp [jk]),
    Finset.sum_singleton] at h
  norm_num [vsub_eq_sub, add_assoc] at h ⊢
  exact h

/-- The image of J_A lies on the radical axis of the incircle and B-excircle. -/
lemma image_on_axis (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    let X := AffineMap.homothety t.centroid (-1 / 2 : ℝ) (t.excenter {i})
    t.insphere.power X = (t.exsphere {j}).power X := by
  intro X
  let M := midpoint ℝ (t.points i) (t.points k)
  have shift : X - M = (-1 / 2 : ℝ) • (t.excenter {i} - t.points j) := by
    dsimp only [X, M]
    rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, centroid_formula t ij ik jk,
      midpoint_eq_smul_add, invOf_eq_inv]
    module
  rw [on_axis_iff t j X (midpoint_on_axis t ij ik jk), shift,
    real_inner_smul_right, bisectors_perp t ij ik jk, mul_zero]

/-- Two different common points would force BJ_A and CJ_A to be parallel,
putting J_A on BC. -/
lemma radical_center_unique (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) {P Q : Point}
    (hP : RadicalCenter t.insphere (t.exsphere {j}) (t.exsphere {k}) P)
    (hQ : RadicalCenter t.insphere (t.exsphere {j}) (t.exsphere {k}) Q) : P = Q := by
  by_contra ne
  obtain ⟨r, hr⟩ := parallel_of_perp (sub_ne_zero.mpr (t.excenter_singleton_ne_incenter j))
    (sub_ne_zero.mpr ne) (bisectors_perp t ij ik jk) ((on_axis_iff t j P hQ.1).mp hP.1)
  obtain ⟨s, hs⟩ := parallel_of_perp (sub_ne_zero.mpr (t.excenter_singleton_ne_incenter k))
    (sub_ne_zero.mpr ne) (bisectors_perp t ik ij jk.symm) ((on_axis_iff t k P hQ.2).mp hP.2)
  have col : Collinear ℝ ({t.excenter {i}, t.points j, t.points k} : Set Point) := by
    refine (collinear_iff_exists_forall_eq_smul_vadd _).mpr ⟨t.excenter {i}, P - Q, ?_⟩
    simp only [Set.forall_mem_insert, Set.forall_mem_singleton, vadd_eq_add]
    exact ⟨⟨0, by simp⟩, ⟨-r, by rw [neg_smul, hr, neg_sub, sub_add_cancel]⟩,
      ⟨-s, by rw [neg_smul, hs, neg_sub, sub_add_cancel]⟩⟩
  exact (t.excenterExists {i}).excenter_notMem_affineSpan_pair j k
    (col.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) (t.independent.injective.ne jk))

/-- The homothety about G of ratio −1/2 takes each excenter to the radical center
of the other three circles. This also proves existence and uniqueness. -/
public theorem radical_center_iff (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (X : Point) :
    RadicalCenter t.insphere (t.exsphere {j}) (t.exsphere {k}) X ↔
      X = AffineMap.homothety t.centroid (-1 / 2 : ℝ) (t.excenter {i}) := by
  have h : RadicalCenter t.insphere (t.exsphere {j}) (t.exsphere {k})
      (AffineMap.homothety t.centroid (-1 / 2 : ℝ) (t.excenter {i})) :=
    ⟨image_on_axis t ij ik jk, image_on_axis t ik ij jk.symm⟩
  exact ⟨fun hx => radical_center_unique t ij ik jk hx h, fun he => he.symm ▸ h⟩

/-- The barycentric coordinate at A is positive for G and negative for J_A. -/
lemma centroid_ne_excenter (i : Fin 3) : t.centroid ≠ t.excenter {i} := by
  intro h
  rw [t.centroid_eq_affineCombination, (t.excenterExists {i}).affineCombination_eq_excenter_iff
    (Finset.sum_centroidWeights_eq_one_of_nonempty ℝ _ Finset.univ_nonempty)] at h
  have neg := t.sign_excenterWeights_singleton_neg i
  rw [← h, Finset.centroidWeights_apply, sign_eq_neg_one_iff] at neg
  norm_num at neg

/-- G lies strictly inside the segment from X to J_A. -/
lemma centroid_between (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) {X : Point}
    (hx : RadicalCenter t.insphere (t.exsphere {j}) (t.exsphere {k}) X) :
    Sbtw ℝ X t.centroid (t.excenter {i}) := by
  have hg : AffineMap.lineMap X (t.excenter {i}) (1 / 3 : ℝ) = t.centroid := by
    rw [(radical_center_iff t ij ik jk X).mp hx, AffineMap.lineMap_apply_module,
      AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
    module
  have ne : X ≠ t.excenter {i} := by
    intro he
    rw [he, AffineMap.lineMap_same_apply] at hg
    exact centroid_ne_excenter t i hg.symm
  rw [← hg]
  exact sbtw_lineMap_iff.mpr ⟨ne, by norm_num⟩

/-- With A, B, C numbered 0, 1, 2, the three lines concur at the centroid. -/
public theorem solution (X Y Z : Point)
    (hx : RadicalCenter t.insphere (t.exsphere {1}) (t.exsphere {2}) X)
    (hy : RadicalCenter t.insphere (t.exsphere {0}) (t.exsphere {2}) Y)
    (hz : RadicalCenter t.insphere (t.exsphere {0}) (t.exsphere {1}) Z) :
    ∃ G ∈ line[ℝ, X, t.excenter {0}],
      G ∈ line[ℝ, Y, t.excenter {1}] ∧ G ∈ line[ℝ, Z, t.excenter {2}] :=
  ⟨t.centroid,
    (centroid_between t (i := 0) (by decide) (by decide) (by decide) hx).wbtw.mem_affineSpan,
    (centroid_between t (i := 1) (by decide) (by decide) (by decide) hy).wbtw.mem_affineSpan,
    (centroid_between t (i := 2) (by decide) (by decide) (by decide) hz).wbtw.mem_affineSpan⟩

end Bariz.International.IGMOChristmas2022.P3
