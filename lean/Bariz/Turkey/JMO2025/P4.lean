module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Sphere

import Mathlib.Analysis.InnerProductSpace.TwoDim
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey Junior Mathematical Olympiad 2025, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3734795p36720261) ·
[Author's solution](https://hakan-karakus.com/problems#2025-turkiye-junior-national-p4)

## Restatement

Let $ABCD$ be a convex quadrilateral with perpendicular diagonals meeting at $E$.
Let $M$ be the midpoint of $BD$ and suppose $M\ne E$. The circumcircle of $AEM$
meets the circumcircles of $BEC$ and $DEC$ again at $K$ and $L$, respectively.
Prove that $KM=LM$.

Proposed by Hakan Karakuş.

## Solution

Since $BKEC$ and $AKEM$ are cyclic, we have $\angle KBE=\angle KCE$ and $\angle
KME=\angle KAE$, where the angles are directed modulo $180^\circ$. Hence $\triangle
BKM\sim\triangle CKA$. Similarly, $\triangle DLM\sim\triangle CLA$.

![K and L on the circle with diameter AM](../../../../static/figures/jmo2025-p4.png)

As $BM=DM$, these similarities give

$$
\frac{KM}{KA}=\frac{BM}{AC}=\frac{DM}{AC}=\frac{LM}{LA}.
$$

The points $A,K,E,M,L$ are concyclic, so $\angle AKM=\angle ALM=\angle AEM=90^\circ$.
Thus the right triangles $AKM$ and $ALM$ are similar. Since they have the same
hypotenuse $AM$, they are congruent. Hence $KM=LM$. $\square$
-/

open EuclideanGeometry
open scoped Affine EuclideanSpace Module.Oriented.Arbitrary RealInnerProductSpace

namespace Bariz.Turkey.JMO2025.P4

public abbrev Point := EuclideanSpace ℝ (Fin 2)

variable {A B C D E M K L U V W X : Point}

local notation "J" => Orientation.rightAngleRotation
  (Module.Oriented.positiveOrientation : Orientation ℝ Point (Fin 2))

/-- Any vector perpendicular to v is a multiple of the quarter-turn of v. -/
lemma quarter_turn {u v : Point} (hv : v ≠ 0) (h : ⟪u, v⟫ = 0) :
    ∃ r : ℝ, r • J v = u := by
  have ne : J v ≠ 0 := (map_ne_zero_iff J (J).injective).mpr hv
  exact Submodule.mem_span_singleton.mp
    (Submodule.mem_span_singleton_of_inner_eq_zero_of_inner_eq_zero hv ne
      (by rw [real_inner_comm, h]) (by simp))

/-- The similarity of BKM and CKA in vector form. Write x = KA, y = KM,
u = AC and v = MB as directed vectors. The three perpendicularities say
that the corresponding sides all differ by a quarter-turn and a scaling. -/
lemma similar_triangles {x y u v : Point} (xy : ⟪x, y⟫ = 0) (uv : ⟪u, v⟫ = 0)
    (third : ⟪x + u, y + v⟫ = 0) (cross : ⟪x, v⟫ ≠ 0) :
    ‖y‖ * ‖u‖ = ‖x‖ * ‖v‖ := by
  rw [inner_add_left, inner_add_right, inner_add_right, xy, uv, zero_add, add_zero] at third
  have hv : v ≠ 0 := by rintro rfl; simp at cross
  have hy : y ≠ 0 := by
    rintro rfl
    rw [inner_zero_right, add_zero] at third
    exact cross third
  obtain ⟨r, hr⟩ := quarter_turn hy xy
  obtain ⟨s, hs⟩ := quarter_turn hv uv
  have ne : ⟪J y, v⟫ ≠ 0 := by
    rw [← hr, real_inner_smul_left] at cross
    exact right_ne_zero_of_mul cross
  have eq : r = s := by
    rw [← hr, ← hs, real_inner_smul_left, real_inner_smul_left,
      real_inner_comm y (J v), Orientation.inner_rightAngleRotation_swap] at third
    apply mul_right_cancel₀ ne
    linarith
  rw [← hr, ← hs, eq, norm_smul, norm_smul, LinearIsometryEquiv.norm_map,
    LinearIsometryEquiv.norm_map]
  ring

/-- Vectors along the two diagonals are perpendicular. -/
lemma along_diagonals (h : ⟪C - A, D - B⟫ = 0)
    (hu : U ∈ line[ℝ, A, C]) (hv : V ∈ line[ℝ, A, C])
    (hw : W ∈ line[ℝ, B, D]) (hx : X ∈ line[ℝ, B, D]) :
    ⟪U - V, W - X⟫ = 0 := by
  have left := AffineSubspace.vsub_mem_direction hu hv
  have right := AffineSubspace.vsub_mem_direction hw hx
  rw [direction_affineSpan, vectorSpan_pair_rev, vsub_eq_sub, vsub_eq_sub] at left right
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp left
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp right
  rw [← hr, ← hs, real_inner_smul_left, real_inner_smul_right, h, mul_zero, mul_zero]

/-- A right angle subtended by a chord at E gives a right angle at K as well. -/
lemma right_on_circle {Γ : Sphere Point} (ha : A ∈ Γ) (he : E ∈ Γ) (hm : M ∈ Γ) (hk : K ∈ Γ)
    (ae : A ≠ E) (em : E ≠ M) (perp : ⟪A - E, M - E⟫ = 0) :
    ⟪A - K, M - K⟫ = 0 := by
  have diameter := Sphere.isDiameter_of_angle_eq_pi_div_two ha he hm ae em
    ((InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).mp perp)
  exact (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).mpr
    (Sphere.angle_eq_pi_div_two_iff_mem_sphere_of_isDiameter diameter |>.mpr hk)

/-- A vector perpendicular to both diagonals vanishes. -/
lemma zero_of_perpendicular {u v w : Point} (hu : u ≠ 0) (hv : v ≠ 0)
    (uv : ⟪u, v⟫ = 0) (uw : ⟪u, w⟫ = 0) (wv : ⟪w, v⟫ = 0) : w = 0 := by
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp
    (Submodule.mem_span_singleton_of_inner_eq_zero_of_inner_eq_zero hu hv uw uv)
  rw [← hr, real_inner_smul_left] at wv
  have hz := (mul_eq_zero.mp wv).resolve_right (mt inner_self_eq_zero.mp hv)
  rw [← hr, hz, zero_smul]

/-- For K, the second intersection, the side ratio is KM/KA = BM/AC.
We cross-multiply so that no division is needed. -/
lemma side_ratio (ca : C ≠ A) (bm : B ≠ M) (ke : K ≠ E)
    (uv : ⟪C - A, B - M⟫ = 0) (av : ⟪A - E, B - M⟫ = 0)
    (um : ⟪C - A, M - E⟫ = 0) (akm : ⟪A - K, M - K⟫ = 0) (ckb : ⟪C - K, B - K⟫ = 0) :
    dist M K * dist C A = dist A K * dist B M := by
  have third : ⟪A - K + (C - A), M - K + (B - M)⟫ = 0 := by
    rw [add_comm, sub_add_sub_cancel, add_comm (M - K), sub_add_sub_cancel, ckb]
  have cross : ⟪A - K, B - M⟫ ≠ 0 := by
    intro h
    simp only [inner_add_left, inner_add_right, akm, uv, h, add_zero, zero_add] at third
    apply ke.symm
    apply sub_eq_zero.mp
    apply zero_of_perpendicular (sub_ne_zero.mpr ca) (sub_ne_zero.mpr bm) uv
    · rw [← sub_sub_sub_cancel_left K E M, inner_sub_right, third, um, sub_zero]
    · rw [← sub_sub_sub_cancel_left K E A, inner_sub_left, h, av, sub_zero]
  simpa only [dist_eq_norm] using similar_triangles akm uv third cross

/-- In the right triangle AKM, the hypotenuse and the leg ratio determine KM. -/
lemma leg_formula (right : ⟪A - K, M - K⟫ = 0)
    (ratio : dist M K * dist C A = dist A K * dist B M) :
    dist M K ^ 2 * (dist C A ^ 2 + dist B M ^ 2) = dist A M ^ 2 * dist B M ^ 2 := by
  have pyth : dist A M ^ 2 = dist A K ^ 2 + dist M K ^ 2 := by
    rw [dist_eq_norm, ← sub_sub_sub_cancel_right A M K, norm_sub_sq_real, right,
      ← dist_eq_norm, ← dist_eq_norm, mul_zero, sub_zero]
  rw [mul_add, ← mul_pow, ratio, mul_pow, pyth, add_mul]

/-- The diagonals meet strictly inside both segments. As the circle AEM
is defined, E and M are distinct. K and L are the intersections other than E. -/
public theorem solution {Γ Ω Ψ : Sphere Point}
    (ac : Sbtw ℝ A E C) (bd : Sbtw ℝ B E D) (perp : ⟪C - A, D - B⟫ = 0)
    (hm : M = midpoint ℝ B D) (em : E ≠ M)
    (main : A ∈ Γ ∧ E ∈ Γ ∧ M ∈ Γ ∧ K ∈ Γ ∧ L ∈ Γ)
    (first : C ∈ Ω ∧ E ∈ Ω ∧ B ∈ Ω ∧ K ∈ Ω)
    (second : C ∈ Ψ ∧ E ∈ Ψ ∧ D ∈ Ψ ∧ L ∈ Ψ)
    (ke : K ≠ E) (le : L ≠ E) : dist K M = dist L M := by
  obtain ⟨ha, he, hmΓ, hk, hl⟩ := main
  obtain ⟨hc₁, he₁, hb₁, hk₁⟩ := first
  obtain ⟨hc₂, he₂, hd₂, hl₂⟩ := second
  have a := left_mem_affineSpan_pair ℝ A C
  have c := right_mem_affineSpan_pair ℝ A C
  have b := left_mem_affineSpan_pair ℝ B D
  have d := right_mem_affineSpan_pair ℝ B D
  have e := ac.wbtw.mem_affineSpan
  have e' := bd.wbtw.mem_affineSpan
  have middle : Sbtw ℝ B M D := hm.symm ▸ sbtw_midpoint_of_ne ℝ bd.left_ne_right
  have m := middle.wbtw.mem_affineSpan
  have equal : dist D M = dist B M := by
    rw [hm]
    exact (dist_left_midpoint_eq_dist_right_midpoint (𝕜 := ℝ) B D).symm
  -- The three diameters AM, BC and DC give four right angles.
  have am := along_diagonals perp a e m e'
  have akm := right_on_circle ha he hmΓ hk ac.left_ne em am
  have alm := right_on_circle ha he hmΓ hl ac.left_ne em am
  have ckb := right_on_circle hc₁ he₁ hb₁ hk₁ ac.right_ne bd.left_ne.symm
    (along_diagonals perp c e b e')
  have cld := right_on_circle hc₂ he₂ hd₂ hl₂ ac.right_ne bd.right_ne.symm
    (along_diagonals perp c e d e')
  -- Apply the same similarity twice, once on each side of M.
  have rk := side_ratio ac.left_ne_right.symm middle.left_ne ke
    (along_diagonals perp c a b m) (along_diagonals perp a e b m)
    (along_diagonals perp c a m e') akm ckb
  have rl := side_ratio ac.left_ne_right.symm middle.right_ne le
    (along_diagonals perp c a d m) (along_diagonals perp a e d m)
    (along_diagonals perp c a m e') alm cld
  have fk := leg_formula akm rk
  have fl := leg_formula alm rl
  rw [equal] at fl
  have pos := dist_pos.mpr ac.left_ne_right.symm
  rw [dist_comm K M, dist_comm L M, ← sq_eq_sq₀ dist_nonneg dist_nonneg]
  exact mul_right_cancel₀ (by positivity : dist C A ^ 2 + dist B M ^ 2 ≠ 0) (fk.trans fl.symm)

end Bariz.Turkey.JMO2025.P4
