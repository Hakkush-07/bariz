module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Circumcenter
public import Mathlib.Geometry.Euclidean.Incenter.Basic

import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Turkey EGMO Team Selection Test 2025, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3496650p33954202) ·
[Author's solution](https://hakan-karakus.com/problems#2025-turkiye-egmo-tst-p5)

## Restatement

In triangle $ABC$, the incircle touches $BC$ at $D$. The excircle opposite $B$
touches the line $AB$ at $X$, and the excircle opposite $C$ touches the line $AC$ at $Y$.
Let $T$ be the midpoint of $AD$ and $U$ the circumcenter of triangle $AXY$.
Prove that $UT\perp BC$.

## Solution

Let $J_A,J_B,J_C$ be the excenters of triangle $ABC$ opposite $A,B,C$, respectively.
Let $K$ and $I$ be the circumcenter and orthocenter of triangle $J_AJ_BJ_C$,
respectively. Here $I$ is the incenter of $ABC$, and $B$ and $C$ are the feet of the
altitudes from $J_B$ and $J_C$ in triangle $J_AJ_BJ_C$. Let $P$ be the antipode of $A$
on the circumcircle of triangle $AXY$.

![The excenters and the antipode of A](../../../../static/figures/gtst2025-p5.png)

**Claim.** Let $ABC$ be a triangle, $O$ be its circumcenter, $H$ be its orthocenter,
and $D$, $E$, $F$ be the feet of altitudes from the vertices $A$, $B$, $C$,
respectively. Let $O'$ be the reflection of $O$ with respect to the line $BC$. Then,
$O'H\perp EF$.

*Proof.* Since $OO'\perp BC$, we have $OO'\parallel AH$. If $M$ is the midpoint of
$BC$, then $OO'=2OM$. The Euler-line relations also give $2OM=AH$, so $OO'=AH$. Thus
$AHO'O$ is a parallelogram and $O'H\parallel AO$. Since $AO\perp EF$, it follows that
$O'H\perp EF$. $\square$

We will show that $K$ and $P$ are symmetric with respect to the line $J_BJ_C$.
Applying the claim to triangle $J_AJ_BJ_C$ will then show that $P,I,D$ are collinear,
and $UT\perp BC$ will follow since $U$ and $T$ are the midpoints of $AP$ and $AD$.

Since $\angle PYA=\angle PXA=90^\circ$, the points $J_C,Y,P$ are collinear, as are
$J_B,X,P$. Thus
$$
\angle PJ_CA=90^\circ-\angle J_CAY=\frac{\angle BAC}{2},
$$
and similarly $\angle PJ_BA=\frac{\angle BAC}{2}$. We also have
$$
\angle KJ_CA=90^\circ-\angle J_CJ_AJ_B=\frac{\angle BAC}{2},
$$
and similarly $\angle KJ_BA=\frac{\angle BAC}{2}$. Thus reflecting the lines $J_BP$
and $J_CP$ in $J_BJ_C$ gives $J_BK$ and $J_CK$, respectively. Therefore $P$ and $K$
are symmetric with respect to $J_BJ_C$, completing the proof. $\square$

## Formalization

Let $s$ be the semiperimeter of $ABC$. Equal tangents to the incircle give
$BA-BD=CA-CD$, so $BD-CD=BA-CA$.

Let the excircle opposite $B$ touch $AC$ at $W$ and line $BC$ beyond $C$ at $Z$.
Since $A$ is between $B$ and $X$, equal tangents give
$$
2BX=BX+BZ=(BA+AW)+(BC+CW)=2s.
$$
Similarly $CY=s$. Taking powers of $B$ and $C$ with respect to $(AXY)$ gives
$$
BU^2-AU^2=BA\cdot BX,\qquad CU^2-AU^2=CA\cdot CY.
$$
Subtracting, we get $BU^2-CU^2=(BA-CA)s$.

Now apply Apollonius's theorem to the medians $BT$ and $CT$ and subtract.
Since $BD+CD=BC$, we obtain
$$
\begin{aligned}
2(BT^2-CT^2)
&=BA^2-CA^2+BD^2-CD^2\\
&=(BA-CA)(BA+CA+BC)=2(BA-CA)s.
\end{aligned}
$$
Hence $BU^2-CU^2=BT^2-CT^2$. Expanding gives
$\overrightarrow{TU}\cdot\overrightarrow{BC}=0$.

Finally, $BD\le BA$ gives $BT\le BA$ since $T$ is the midpoint of $AD$.
But $BU^2\ge BA\cdot BX>BA^2$, so $U\ne T$. Thus $UT\perp BC$.
-/

open EuclideanGeometry
open scoped Affine EuclideanSpace RealInnerProductSpace

namespace Bariz.Turkey.GTST2025.P5

public abbrev Point := EuclideanSpace ℝ (Fin 2)

variable {A B C D T U X Y : Point}

/-- The two tangents drawn from vertex i to the same circle have equal lengths.
The empty set chooses the incircle, and {i} chooses the excircle opposite i. -/
lemma equal_tangents (t : Affine.Triangle ℝ Point) (signs : Finset (Fin 3))
    {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) :
    dist (t.points i) (t.touchpoint signs j) = dist (t.points i) (t.touchpoint signs k) := by
  have tangent := (t.excenterExists signs).isTangentAt_touchpoint
  exact (tangent j).dist_eq_of_mem_of_mem (tangent k)
    (t.points_mem_affineSpan_faceOpposite.mpr ij) (t.points_mem_affineSpan_faceOpposite.mpr ik)

lemma split_side (h : Sbtw ℝ B D C) : dist B C = dist B D + dist C D := by
  rw [dist_comm C D, h.wbtw.dist_add_dist]

/-- Cancel the equal tangents from A to the incircle to get BD − CD = BA − CA. -/
lemma incircle_difference (t : Affine.Triangle ℝ Point) :
    dist (t.points 1) (t.touchpoint ∅ 0) - dist (t.points 2) (t.touchpoint ∅ 0) =
      dist (t.points 1) (t.points 0) - dist (t.points 2) (t.points 0) := by
  have ab : Sbtw ℝ (t.points 1) (t.touchpoint ∅ 2) (t.points 0) :=
    t.sbtw_touchpoint_empty (by decide) (by decide) (by decide)
  have ac : Sbtw ℝ (t.points 2) (t.touchpoint ∅ 1) (t.points 0) :=
    t.sbtw_touchpoint_empty (by decide) (by decide) (by decide)
  rw [split_side ab, split_side ac]
  linarith only [equal_tangents t ∅ (i := 0) (j := 1) (k := 2) (by decide) (by decide),
    equal_tangents t ∅ (i := 1) (j := 0) (k := 2) (by decide) (by decide),
    equal_tangents t ∅ (i := 2) (j := 0) (k := 1) (by decide) (by decide)]

/-- Each tangent from vertex i to its opposite excircle has length s. -/
lemma excircle_length (t : Affine.Triangle ℝ Point) {i j k : Fin 3}
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    dist (t.points i) (t.touchpoint {i} k) =
      (dist (t.points i) (t.points j) + dist (t.points k) (t.points j) +
        dist (t.points i) (t.points k)) / 2 := by
  have left := (t.touchpoint_singleton_sbtw ik ij jk.symm).symm.wbtw.dist_add_dist
  have right := (t.touchpoint_singleton_sbtw ij ik jk).symm.wbtw.dist_add_dist
  have base := split_side (t.sbtw_touchpoint_singleton ik.symm jk.symm ij)
  linarith only [left, right, base, equal_tangents t {i} ij ik,
    equal_tangents t {i} ij.symm jk, equal_tangents t {i} ik.symm jk.symm]

/-- Moving B and C along their lines through A preserves noncollinearity. -/
lemma triangle_on_extensions (abc : AffineIndependent ℝ ![A, B, C])
    (hx : Sbtw ℝ B A X) (hy : Sbtw ℝ C A Y) : AffineIndependent ℝ ![A, X, Y] := by
  have abx : Collinear ℝ ({A, B, X} : Set Point) := by
    rw [Set.insert_comm]
    exact hx.wbtw.collinear
  have acy : Collinear ℝ ({A, C, Y} : Set Point) := by
    rw [Set.insert_comm]
    exact hy.wbtw.collinear
  have cax := affineIndependent_of_affineIndependent_collinear_ne
    abc.comm_right.comm_left abx hx.right_ne.symm
  have xay := affineIndependent_of_affineIndependent_collinear_ne
    cax.comm_left.comm_right.comm_left acy hy.right_ne.symm
  exact xay.comm_left

/-- Number A, B, C by 0, 1, 2. The last index in a touchpoint specifies the
opposite side. Thus X is on AB and Y is on AC. -/
@[expose] public noncomputable def contactTriangle (t : Affine.Triangle ℝ Point) :
    Affine.Triangle ℝ Point where
  points := ![t.points 0, t.touchpoint {1} 2, t.touchpoint {2} 1]
  independent := by
    have abc : AffineIndependent ℝ ![t.points 0, t.points 1, t.points 2] :=
      affineIndependent_iff_not_collinear_set.mpr
        ((affineIndependent_iff_not_collinear_of_ne
          (i₁ := 0) (i₂ := 1) (i₃ := 2) (by decide) (by decide) (by decide)).mp t.independent)
    exact triangle_on_extensions abc
      (t.touchpoint_singleton_sbtw (by decide) (by decide) (by decide)).symm
      (t.touchpoint_singleton_sbtw (by decide) (by decide) (by decide)).symm

/-- Power of B for the circle through A and X, with A between B and X.
Stewart's theorem on triangle UBX gives the signed identity directly. -/
lemma secant_power (hx : Sbtw ℝ B A X) (eq : dist A U = dist X U) :
    dist B U ^ 2 - dist A U ^ 2 = dist B A * dist B X := by
  have stewart := dist_sq_mul_dist_add_dist_sq_mul_dist U B X A hx.angle₁₂₃_eq_pi
  rw [dist_comm U B, dist_comm U X, dist_comm U A, ← eq, dist_comm X A] at stewart
  apply mul_right_cancel₀ (dist_pos.mpr hx.right_ne.symm).ne'
  rw [← hx.wbtw.dist_add_dist] at stewart ⊢
  linarith only [stewart]

/-- Subtract Apollonius's identities for the medians BT and CT. -/
lemma midpoint_difference (hd : Sbtw ℝ B D C)
    (diff : dist B D - dist C D = dist B A - dist C A) :
    dist B (midpoint ℝ A D) ^ 2 - dist C (midpoint ℝ A D) ^ 2 =
      (dist B A - dist C A) * ((dist B A + dist C A + dist B C) / 2) := by
  have base : dist B D ^ 2 - dist C D ^ 2 = (dist B A - dist C A) * dist B C := by
    rw [← diff, split_side hd]
    ring
  have bt := dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq B A D
  have ct := dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq C A D
  linarith only [base, bt, ct]

/-- The center is farther from B than A is, whereas the midpoint is no farther. -/
lemma center_ne_midpoint (hd : Sbtw ℝ B D C) (hx : Sbtw ℝ B A X)
    (diff : dist B D - dist C D = dist B A - dist C A)
    (power : dist B U ^ 2 - dist A U ^ 2 = dist B A * dist B X) :
    U ≠ midpoint ℝ A D := by
  have bd : dist B D ≤ dist B A := by
    have tri := dist_triangle B A C
    rw [dist_comm A C, split_side hd] at tri
    linarith only [tri, diff]
  have bt := (wbtw_midpoint ℝ A D).dist_le_max_dist B
  rw [dist_comm A B, dist_comm D B, max_eq_left bd, dist_comm _ B] at bt
  have longer : dist B A < dist B X := by
    rw [← hx.wbtw.dist_add_dist]
    exact lt_add_of_pos_right _ (dist_pos.mpr hx.right_ne.symm)
  have ub : dist B A < dist B U := by
    apply (sq_lt_sq₀ dist_nonneg dist_nonneg).mp
    linarith only [power, sq_nonneg (dist A U),
      mul_lt_mul_of_pos_left longer (dist_pos.mpr hx.left_ne)]
  exact fun eq => ub.not_ge (eq.symm ▸ bt)

/-- Equal differences of squared distances to B and C mean equal projections onto BC. -/
lemma perpendicular (h : dist B U ^ 2 - dist C U ^ 2 = dist B T ^ 2 - dist C T ^ 2) :
    ⟪U - T, C - B⟫ = 0 := by
  simp only [dist_eq_norm, norm_sub_sq_real] at h
  rw [real_inner_comm, inner_sub_left, inner_sub_right, inner_sub_right]
  linarith only [h]

/-- With the vertices of t in the order A, B, C, the line UT is perpendicular to BC. -/
public theorem solution (t : Affine.Triangle ℝ Point) :
    let A := t.points 0
    let B := t.points 1
    let C := t.points 2
    let D := t.touchpoint ∅ 0
    let T := midpoint ℝ A D
    let U := (contactTriangle t).circumcenter
    U ≠ T ∧ ⟪U - T, C - B⟫ = 0 := by
  intro A B C D T U
  let X := t.touchpoint {1} 2
  let Y := t.touchpoint {2} 1
  have hd : Sbtw ℝ B D C := t.sbtw_touchpoint_empty (by decide) (by decide) (by decide)
  have hx : Sbtw ℝ B A X :=
    (t.touchpoint_singleton_sbtw (by decide) (by decide) (by decide)).symm
  have hy : Sbtw ℝ C A Y :=
    (t.touchpoint_singleton_sbtw (by decide) (by decide) (by decide)).symm
  have radius := (contactTriangle t).dist_circumcenter_eq_circumradius
  have ax : dist A U = dist X U := (radius 0).trans (radius 1).symm
  have ay : dist A U = dist Y U := (radius 0).trans (radius 2).symm
  have powerB := secant_power hx ax
  have powerC := secant_power hy ay
  have diff : dist B D - dist C D = dist B A - dist C A := incircle_difference t
  refine ⟨center_ne_midpoint hd hx diff powerB, perpendicular ?_⟩
  have bx : dist B X = (dist B A + dist C A + dist B C) / 2 :=
    excircle_length t (by decide) (by decide) (by decide)
  have cy : dist C Y = (dist C A + dist B A + dist C B) / 2 :=
    excircle_length t (by decide) (by decide) (by decide)
  rw [bx] at powerB
  rw [cy, dist_comm C B] at powerC
  dsimp only [T]
  rw [midpoint_difference hd diff]
  linarith only [powerB, powerC]

end Bariz.Turkey.GTST2025.P5
