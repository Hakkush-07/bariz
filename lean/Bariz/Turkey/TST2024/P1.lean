module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Circumcenter
public import Mathlib.Geometry.Euclidean.Incenter.Basic

import Mathlib.Geometry.Euclidean.Angle.Incenter
import Mathlib.Geometry.Euclidean.Angle.Sphere
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Projection
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2024, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3279885p30201463) ·
[Author's solutions](https://hakan-karakus.com/problems#2024-turkiye-tst-p1)

## Restatement

Let $I$ and $O$ be the incenter and circumcenter of a scalene triangle $ABC$.
The line $AI$ meets the circumcircle again at $P$. The perpendicular to $AI$
through $I$ meets $BC$ at $X$. Let $Y$ be the foot of the perpendicular from
$X$ to $IO$. Prove that $A,P,X,Y$ are concyclic.

Proposed by Hakan Karakuş.

## Solution

Since $P$ is the midpoint of the arc $BC$ not containing $A$, we have
$PB=PC=PI$. Thus $XI$ is tangent to the circle with center $P$ passing through
$B,C,I$. In particular, $X$ lies outside the segment $BC$. Interchanging $B$ and
$C$ if necessary, assume that $B$ lies between $X$ and $C$.

### Solution 1

Let $M$ be the midpoint of $BC$, let the incircle touch $BC$ at $D$, and let $E$ be
the reflection of $D$ across $M$. Let $S=DI\cap AE$.

![The incircle and the circle through AXP](../../../../static/figures/tst2024-p1.png)

**Claim 1.** The points $A,X,P,E$ are concyclic.

*Proof.* The points $X,I,M,P$ are concyclic because $\angle XIP=\angle XMP=90^\circ$.
The $A$-excircle touches $BC$ at $E$, since $BE=CD$. The homothety centered at $A$
taking the incircle to the $A$-excircle takes the antipode of $D$ on the incircle to
$E$. Hence this antipode is $S$. Since $DI=SI$ and $DM=EM$, we obtain $IM\parallel
AE$. Therefore, $\angle EAP=\angle PIM=\angle PXE$, proving that $A,X,P,E$ are
concyclic. $\square$

Let $Z$ be the second intersection of $XP$ with the circumcircle of $ABC$.

**Claim 2.** We have $IZ\perp XP$.

*Proof.* The triangles $XIB$ and $XCI$ are similar because $\angle XIB=90^\circ-\angle
BIP=\frac12\angle C=\angle XCI$. Hence
$$
XI^2=XB\cdot XC=XZ\cdot XP.
$$
The geometric mean theorem in triangle $XIP$ now gives $IZ\perp XP$. $\square$

Let $J$ be the reflection of $I$ over $O$. Let $T$ be the midpoint of $PZ$.

**Claim 3.** The points $X,Y,J,P,E$ are concyclic.

*Proof.* We have $OT\perp PZ$ and, by Claim 2, $IZ\perp PZ$. Therefore, Thales'
theorem gives $JP\perp PZ$. Also, reflection in $O$ takes $I$ to $J$ and the
perpendicular to $BC$ through $D$ to the one through $E$. Thus $\angle JPX=\angle
JEX=\angle JYX=90^\circ$, so $X,Y,J,P,E$ are concyclic. $\square$

Claims 1 and 3 now imply that $A,P,X,Y$ are concyclic, as desired. $\square$

### Solution 2

Let $K=XY\cap AP$, and let $R$ be the circumradius of $ABC$.

**Claim 1.** We have $XI^2=XB\cdot XC$.

*Proof.* The triangles $XIB$ and $XCI$ are similar because $\angle XIB=90^\circ-\angle
BIP=\frac12\angle C=\angle XCI$. $\square$

**Claim 2.** We have $KI^2=KA\cdot KP$.

*Proof.* By Claim 1 and the power-of-a-point theorem,
$$
XI^2=XB\cdot XC=XO^2-R^2.
$$
Since the projection of each of $X,Y,K$ on $IO$ is $Y$, the Pythagorean theorem gives
$$
XO^2-XI^2=YO^2-YI^2=KO^2-KI^2.
$$
Hence $KI^2=KO^2-R^2$. The power of $K$ with respect to the circumcircle of $ABC$
gives $KO^2-R^2=KA\cdot KP$. $\square$

By the geometric mean theorem, $KI^2=KX\cdot KY$, which by Claim 2 also equals
$KA\cdot KP$. Therefore, $A,P,X,Y$ are concyclic. $\square$

## Formalization

Reflect $I$ across $O$ to obtain $J$. We will show that the desired circle
has diameter $XJ$.

The arc midpoint lemma gives $PB=PC=PI$. Thus the circle centered at $P$
through $I$ shares the chord $BC$ with the circumcircle of $ABC$.
Since $X$ lies on $BC$, its powers with respect to the two circles agree.
Writing $R$ for the circumradius and using $XI\perp IP$, we get
$$
XO^2-R^2=XP^2-PI^2=XI^2.
$$

Now take $T=A$ or $T=P$. Since $O$ is the midpoint of $IJ$,
$\overrightarrow{OX}+\overrightarrow{OT}=\overrightarrow{IX}-\overrightarrow{TJ}$.
Taking the dot product with $\overrightarrow{TX}$ and using $XI\perp IT$ gives
$$
XO^2-TO^2=XI^2-\overrightarrow{TX}\cdot\overrightarrow{TJ}.
$$
But $TO=R$, so the power identity gives $\overrightarrow{TX}\cdot\overrightarrow{TJ}=0$.
By Thales' theorem, $A$ and $P$ lie on the circle with diameter $XJ$.
The foot $Y$ lies on it as well, since $J$ lies on $IO$ and $XY\perp IO$.
-/

open EuclideanGeometry
open scoped Affine EuclideanSpace RealInnerProductSpace

namespace Bariz.Turkey.TST2024.P1

public abbrev Point := EuclideanSpace ℝ (Fin 2)

variable {A B C I O P T X : Point}

lemma difference_of_squares (X T O : Point) :
    dist X O ^ 2 - dist T O ^ 2 = ⟪X - T, (X - O) + (T - O)⟫ := by
  rw [← sub_sub_sub_cancel_right X T O, inner_sub_left, inner_add_right, inner_add_right,
    real_inner_comm (X - O) (T - O), real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    ← dist_eq_norm, ← dist_eq_norm]
  ring

/-- Every point of the common chord line BC has equal powers with respect
to the circles centered at O and P. -/
lemma equal_powers (ho : dist B O = dist C O) (hp : dist B P = dist C P)
    (hx : X ∈ line[ℝ, B, C]) :
    dist X O ^ 2 - dist B O ^ 2 = dist X P ^ 2 - dist B P ^ 2 := by
  have perp : ⟪P - O, C - B⟫ = 0 := inner_vsub_vsub_of_dist_eq_of_dist_eq ho hp
  have along : ⟪X - B, P - O⟫ = 0 := by
    obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hx
    rw [← hr, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_sub_cancel_right,
      real_inner_smul_left, real_inner_comm, perp, mul_zero]
  rw [difference_of_squares, difference_of_squares, ← sub_eq_zero, ← inner_sub_right,
    show X - O + (B - O) - (X - P + (B - P)) = (2 : ℝ) • (P - O) by module,
    real_inner_smul_right, along, mul_zero]

/-- The second intersection of AI with the circumcircle is the midpoint
of the arc BC opposite A. This point is equidistant from B, C and I. -/
lemma arc_midpoint (t : Affine.Triangle ℝ Point)
    (hp : P ∈ t.circumsphere) (hai : P ∈ line[ℝ, t.points 0, t.incenter]) (hne : P ≠ t.points 0) :
    dist (t.points 1) P = dist t.incenter P ∧ dist (t.points 2) P = dist t.incenter P := by
  have he : P = t.southPole 0 :=
    ((Sphere.eq_or_eq_secondInter_iff_mem_of_mem_affineSpan_pair
      (t.mem_circumsphere 0) hai).mpr hp).resolve_left hne
  rw [he, dist_comm (t.points 1), dist_comm (t.points 2), dist_comm t.incenter]
  exact ⟨t.dist_southPole_point_eq_dist_southPole_incenter (by decide),
    t.dist_southPole_point_eq_dist_southPole_incenter (by decide)⟩

lemma perpendicular_to_bisector (hp : P ∈ line[ℝ, A, I]) (hxi : ⟪X - I, A - I⟫ = 0) :
    ⟪X - I, P - I⟫ = 0 := by
  rw [Set.pair_comm] at hp
  obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp
  rw [← hr, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_sub_cancel_right,
    real_inner_smul_right, hxi, mul_zero]

/-- Use the circle centered at P through B, C and I to compute the power
of X with respect to the circumcircle. -/
lemma power_at_X (t : Affine.Triangle ℝ Point)
    (hp : P ∈ t.circumsphere) (hai : P ∈ line[ℝ, t.points 0, t.incenter]) (hne : P ≠ t.points 0)
    (hx : X ∈ line[ℝ, t.points 1, t.points 2]) (hip : ⟪X - t.incenter, P - t.incenter⟫ = 0) :
    dist X t.circumcenter ^ 2 - t.circumradius ^ 2 = dist X t.incenter ^ 2 := by
  obtain ⟨pb, pc⟩ := arc_midpoint t hp hai hne
  have ob := t.dist_circumcenter_eq_circumradius 1
  have oc := t.dist_circumcenter_eq_circumradius 2
  rw [← ob, equal_powers (ob.trans oc.symm) (pb.trans pc.symm) hx, pb]
  rw [dist_eq_norm, ← sub_sub_sub_cancel_right X P t.incenter, norm_sub_sq_real, hip,
    ← dist_eq_norm, ← dist_eq_norm, dist_comm P t.incenter]
  ring

/-- Reflect I across O to obtain J. For a circumcircle point T on the line
through I perpendicular to XI, the power identity gives XT ⟂ JT. -/
lemma on_diameter {R : ℝ} (power : dist X O ^ 2 - R ^ 2 = dist X I ^ 2)
    (ht : dist T O = R) (perp : ⟪X - I, T - I⟫ = 0) :
    T ∈ Sphere.ofDiameter X (Equiv.pointReflection O I) := by
  let J := Equiv.pointReflection O I
  have reflected : X - O + (T - O) = (X - I) - (J - T) := by
    rw [show J = O - I + O from Equiv.pointReflection_apply O I]
    module
  have projection : ⟪X - T, X - I⟫ = dist X I ^ 2 := by
    rw [← sub_sub_sub_cancel_right X T I, inner_sub_left, real_inner_comm (X - I) (T - I),
      perp, sub_zero, real_inner_self_eq_norm_sq, dist_eq_norm]
  rw [← ht, difference_of_squares, reflected, inner_sub_right, projection] at power
  rw [← Sphere.angle_eq_pi_div_two_iff_mem_sphere_ofDiameter, EuclideanGeometry.angle,
    ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two, vsub_eq_sub, vsub_eq_sub]
  exact sub_eq_self.mp power

/-- The foot from X to IO lies on the same circle by Thales' theorem. -/
lemma foot_on_diameter (X I O : Point) :
    (orthogonalProjection line[ℝ, I, O] X : Point) ∈
      Sphere.ofDiameter X (Equiv.pointReflection O I) := by
  have hj : Equiv.pointReflection O I ∈ line[ℝ, I, O] := by
    refine mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨2, ?_⟩
    rw [AffineMap.lineMap_apply_module, Equiv.pointReflection_apply, vsub_eq_sub, vadd_eq_add]
    module
  exact Sphere.angle_eq_pi_div_two_iff_mem_sphere_ofDiameter.mp
    (angle_self_orthogonalProjection X hj)

/-- The four points lie on the circle with diameter XJ, where J is the
reflection of the incenter across the circumcenter. -/
public theorem diameter_circle (t : Affine.Triangle ℝ Point) (P X : Point)
    (hp : P ∈ t.circumsphere) (hai : P ∈ line[ℝ, t.points 0, t.incenter]) (hne : P ≠ t.points 0)
    (hx : X ∈ line[ℝ, t.points 1, t.points 2])
    (hxi : ⟪X - t.incenter, t.points 0 - t.incenter⟫ = 0) :
    let Y : Point := orthogonalProjection line[ℝ, t.incenter, t.circumcenter] X
    let J := Equiv.pointReflection t.circumcenter t.incenter
    {t.points 0, P, X, Y} ⊆ (Sphere.ofDiameter X J : Set Point) := by
  intro Y J
  have hip := perpendicular_to_bisector hai hxi
  have power := power_at_X t hp hai hne hx hip
  have radius : dist P t.circumcenter = t.circumradius := mem_sphere.mp hp
  simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
  exact ⟨on_diameter power (t.dist_circumcenter_eq_circumradius 0) hxi,
    on_diameter power radius hip, (Sphere.isDiameter_ofDiameter X J).left_mem,
    foot_on_diameter X t.incenter t.circumcenter⟩

/-- Number A, B, C by 0, 1, 2. The conclusion holds whenever the construction
is defined, without a separate assumption that the triangle is scalene. -/
public theorem solution (t : Affine.Triangle ℝ Point) (P X : Point)
    (hp : P ∈ t.circumsphere) (hai : P ∈ line[ℝ, t.points 0, t.incenter]) (hne : P ≠ t.points 0)
    (hx : X ∈ line[ℝ, t.points 1, t.points 2])
    (hxi : ⟪X - t.incenter, t.points 0 - t.incenter⟫ = 0) :
    let Y : Point := orthogonalProjection line[ℝ, t.incenter, t.circumcenter] X
    Concyclic ({t.points 0, P, X, Y} : Set Point) := by
  let J := Equiv.pointReflection t.circumcenter t.incenter
  exact ⟨(Sphere.ofDiameter X J).cospherical.subset (diameter_circle t P X hp hai hne hx hxi),
    coplanar_of_fact_finrank_eq_two _⟩

end Bariz.Turkey.TST2024.P1
