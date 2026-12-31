module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Sphere

import Mathlib.Geometry.Euclidean.Sphere.Power
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Tactic.Ring

/-!
# Turkey JBMO Team Selection Test 2025, Problem 7

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3566377p34801495) ·
[Author's solution](https://hakan-karakus.com/problems#2025-turkiye-jbmo-tst-p7)

## Restatement

Let $ABCDE$ be a cyclic pentagon with $\angle DAB=90^\circ$. Let $F$ be the
intersection of $EB$ and $AC$, and let $G$ be the intersection of $EC$ and $BD$.
Let $M$ be the midpoint of the arc $AB$ that does not contain $C$.
Given $FG\parallel DE\parallel CM$, find $GE/GD$.

## Solution

**Answer.** $\sqrt{2}$.

Let $P$ be the intersection point of $CM$ and $BD$.

![CM bisects BF and meets BD at P](../../../../static/figures/jtst2025-p7.png)

**Claim 1.** $GP=BP$.

*Proof.* Since $\angle BED=90^\circ$ and $CM\parallel ED$, we have $CM\perp BF$. Since
$\angle MCB=\angle MCA$, triangle $CFB$ is isosceles with $CF=CB$, and hence $CM$
bisects $BF$. Because $FG\parallel CM$, Thales' theorem in triangle $GFB$ gives
$GP=BP$. $\square$

**Claim 2.** $GB\cdot GD=GC\cdot GE$.

*Proof.* Apply the intersecting chords theorem to $BD$ and $CE$ in the
circumcircle of $ABCDE$. $\square$

**Claim 3.** $\dfrac{GD}{GE}=\dfrac{GP}{GC}$.

*Proof.* Since $DE\parallel CP$, triangles $GED$ and $GCP$ are similar, and their
corresponding side lengths give the desired equality. $\square$

Using Claims 2, 1, and 3, respectively, we obtain
$$
\frac{GE}{GD}=\frac{GB}{GC}=\frac{2\cdot GP}{GC}=\frac{2\cdot GD}{GE}.
$$
Therefore, $\left(\dfrac{GE}{GD}\right)^2=2$, and hence $\dfrac{GE}{GD}=\sqrt{2}$.
$\square$
-/

open EuclideanGeometry
open scoped Affine EuclideanSpace Module.Oriented.Arbitrary RealInnerProductSpace Real

namespace Bariz.Turkey.JTST2025.P7

public abbrev Point := EuclideanSpace ℝ (Fin 2)

variable {A B C D E F G M X Y Z : Point} {ω : Sphere Point}

-- Doubling a directed angle lets us compare angles modulo π.
local notation "∡₂ " a:max b:max c:max => (2 : ℤ) • (∡ a b c)

/-- The equal chords $MA$ and $MB$ give the bisector at $C$. -/
lemma bisector (ha : A ∈ ω) (hb : B ∈ ω) (hc : C ∈ ω) (hm : M ∈ ω)
    (ab : A ≠ B) (ac : A ≠ C) (bc : B ≠ C) (am : A ≠ M) (bm : B ≠ M) (cm : C ≠ M)
    (mid : dist M A = dist M B) (fac : F ∈ line[ℝ, A, C]) (fc : F ≠ C) :
    ∡₂ F C M = ∡₂ M C B := by
  have col : Collinear ℝ ({F, C, A} : Set Point) := by
    rw [Set.pair_comm C A]
    exact collinear_insert_of_mem_affineSpan_pair fac
  calc
    ∡₂ F C M = ∡₂ A C M := col.two_zsmul_oangle_eq_left fc ac
    _ = ∡₂ A B M := Sphere.two_zsmul_oangle_eq ha hc hb hm ac.symm cm ab.symm bm
    _ = ∡₂ M A B := by rw [oangle_eq_oangle_of_dist_eq mid]
    _ = ∡₂ M C B := Sphere.two_zsmul_oangle_eq hm ha hc hb am ab cm bc.symm

/-- The directed base angles of $CFB$ have sum $\angle FCB$ modulo $\pi$. -/
lemma base_sum (fc : F ≠ C) (bf : B ≠ F) (cb : C ≠ B) :
    ∡₂ C F B + ∡₂ F B C = ∡₂ F C B := by
  have h := congrArg (fun θ : Real.Angle => (2 : ℤ) • θ)
    (oangle_add_oangle_add_oangle_eq_pi fc bf cb)
  rw [smul_add, smul_add, oangle_rev F C B, smul_neg, Real.Angle.two_zsmul_coe_pi,
    ← sub_eq_add_neg, sub_eq_zero] at h
  exact h

/-- Since $FG$ is parallel to the bisector and perpendicular to $BF$,
the two base angles are equal. -/
lemma isosceles (triangle : ¬ Collinear ℝ ({B, C, F} : Set Point)) (mc : M ≠ C)
    (bis : ∡₂ F C M = ∡₂ M C B) (parallel : line[ℝ, F, G] ∥ line[ℝ, C, M])
    (right : ∡₂ G F B = π) : dist C F = dist C B := by
  obtain ⟨nz, np⟩ := oangle_ne_zero_and_ne_pi_iff_not_collinear.mpr triangle
  have bc := left_ne_of_oangle_ne_zero nz
  have fc := right_ne_of_oangle_ne_zero nz
  have bf := left_ne_right_of_oangle_ne_zero nz
  have gf : G ≠ F := by
    rintro rfl
    rw [oangle_self_left, smul_zero] at right
    exact Real.Angle.pi_ne_zero right.symm
  have turn : ∡₂ C F G = ∡₂ F C M := by
    apply two_zsmul_oangle_of_parallel
    · rw [AffineSubspace.affineSpan_pair_comm (p₁ := C)]
      exact .refl _
    · rw [AffineSubspace.affineSpan_pair_comm (p₁ := G),
        AffineSubspace.affineSpan_pair_comm (p₁ := M)]
      exact parallel
  have base : ∡₂ C F B = ∡₂ F C M + π := by
    rw [← oangle_add fc.symm gf bf, smul_add, turn, right]
  apply dist_eq_of_two_zsmul_oangle_eq _ nz np
  apply add_left_cancel (a := ∡₂ C F B)
  rw [base_sum fc bf bc.symm, ← oangle_add fc mc bc, smul_add, base, bis,
    add_add_add_comm, Real.Angle.coe_pi_add_coe_pi, add_zero]

/-- The diameter $BD$ gives a right angle at $E$, hence also at $F$. -/
lemma right_at_f (right : ∠ D E B = π / 2) (de : D ≠ E) (be : B ≠ E)
    (fb : line[ℝ, F, B] = line[ℝ, E, B]) (fg : line[ℝ, F, G] ∥ line[ℝ, D, E]) :
    ∡₂ G F B = π := by
  have h : ∡₂ G F B = ∡₂ D E B := by
    apply two_zsmul_oangle_of_parallel
    · rwa [AffineSubspace.affineSpan_pair_comm (p₁ := G)]
    · rw [AffineSubspace.affineSpan_pair_comm (p₁ := B), fb,
        AffineSubspace.affineSpan_pair_comm (p₁ := E)]
      exact .refl _
  rw [h, Real.Angle.two_zsmul_eq_pi_iff, ← Real.Angle.abs_toReal_eq_pi_div_two_iff,
    ← angle_eq_abs_oangle_toReal de be]
  exact right

/-- Project onto $BF$, with origin at $G$ and scale factor $BF$.
The projections of $D,E$ coincide, and $C$ projects to the midpoint of $BF$. -/
lemma projections (iso : dist C F = dist C B) (right : ∡₂ G F B = π)
    (fg : line[ℝ, F, G] ∥ line[ℝ, D, E]) :
    ⟪B - G, B - F⟫ = dist F B ^ 2 ∧
    ⟪C - G, B - F⟫ = dist F B ^ 2 / 2 ∧
    ⟪D - G, B - F⟫ = ⟪E - G, B - F⟫ := by
  have perp : ⟪G - F, B - F⟫ = 0 := by
    rw [InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
    change ∠ G F B = π / 2
    rcases Real.Angle.two_zsmul_eq_pi_iff.mp right with h | h
    · exact angle_eq_pi_div_two_of_oangle_eq_pi_div_two h
    · exact angle_eq_pi_div_two_of_oangle_eq_neg_pi_div_two h
  have proj (X : Point) : ⟪X - G, B - F⟫ = ⟪X - F, B - F⟫ := by
    rw [← sub_sub_sub_cancel_right X G F, inner_sub_left, perp, sub_zero]
  refine ⟨?_, ?_, ?_⟩
  · rw [proj, real_inner_self_eq_norm_sq, dist_comm F B, dist_eq_norm]
  · rw [proj]
    have mid := AffineSubspace.mem_perpBisector_iff_inner_eq.mp
      (AffineSubspace.mem_perpBisector_iff_dist_eq.mpr iso)
    rwa [vsub_eq_sub, vsub_eq_sub] at mid
  · obtain ⟨t, ht⟩ := AffineSubspace.direction_affineSpan_pair_le_iff_exists_smul.mp
      fg.direction_eq.symm.le
    change t • (G - F) = E - D at ht
    rw [eq_comm, ← sub_eq_zero, ← inner_sub_left, sub_sub_sub_cancel_right,
      ← ht, real_inner_smul_left, perp, mul_zero]

/-- Along one line through $G$, projections scale by a signed factor
and lengths scale by its absolute value. -/
lemma on_secant (h : G ∈ line[ℝ, X, Y]) (gy : G ≠ Y) (v : Point) :
    ∃ t : ℝ, ⟪X - G, v⟫ = t * ⟪Y - G, v⟫ ∧ dist G X = |t| * dist G Y := by
  have hx : X ∈ line[ℝ, G, Y] := by
    rw [affineSpan_pair_eq_of_left_mem_of_ne h gy]
    exact left_mem_affineSpan_pair _ _ _
  rw [← vsub_vadd X G, vadd_left_mem_affineSpan_pair] at hx
  obtain ⟨t, ht⟩ := hx
  change t • (Y - G) = X - G at ht
  refine ⟨t, ?_, ?_⟩
  · rw [← ht, real_inner_smul_left]
  · rw [dist_comm G X, dist_comm G Y, dist_eq_norm, dist_eq_norm, ← ht, norm_smul,
      Real.norm_eq_abs]

/-- The projected lengths give $GB/GD = 2\,GC/GE$. -/
lemma secant_ratios (fb : F ≠ B) (iso : dist C F = dist C B)
    (right : ∡₂ G F B = π) (fg : line[ℝ, F, G] ∥ line[ℝ, D, E])
    (gbd : G ∈ line[ℝ, B, D]) (gce : G ∈ line[ℝ, C, E]) (gd : G ≠ D) (ge : G ≠ E) :
    ∃ r : ℝ, 0 < r ∧ dist G B = 2 * r * dist G D ∧ dist G C = r * dist G E := by
  obtain ⟨pb, pc, same⟩ := projections iso right fg
  obtain ⟨s, ps, gb⟩ := on_secant gbd gd (B - F)
  obtain ⟨t, pt, gc⟩ := on_secant gce ge (B - F)
  rw [pb, same] at ps
  rw [pc] at pt
  have pos : 0 < dist F B ^ 2 := pow_pos (dist_pos.mpr fb) _
  have ne : ⟪E - G, B - F⟫ ≠ 0 := by
    intro zero
    rw [zero, mul_zero] at ps
    exact pos.ne' ps
  have scale : s = 2 * t := by
    apply mul_right_cancel₀ ne
    rw [mul_assoc, ← ps, ← pt]
    ring
  have ht : t ≠ 0 := by
    intro zero
    rw [zero, zero_mul] at pt
    exact (half_pos pos).ne' pt
  rw [scale, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at gb
  exact ⟨|t|, abs_pos.mpr ht, gb, gc⟩

/-- Power of $G$ gives the second relation between the secants. -/
lemma ratio_from_power (gd : G ≠ D)
    (power : dist G B * dist G D = dist G C * dist G E)
    (ratios : ∃ r : ℝ, 0 < r ∧ dist G B = 2 * r * dist G D ∧ dist G C = r * dist G E) :
    dist G E / dist G D = Real.sqrt 2 := by
  obtain ⟨r, hr, gb, gc⟩ := ratios
  rw [gb, gc, mul_assoc, ← sq, mul_assoc r, ← sq, mul_comm 2, mul_assoc] at power
  apply (sq_eq_sq₀ (div_nonneg dist_nonneg dist_nonneg) (Real.sqrt_nonneg _)).mp
  rw [div_pow, Real.sq_sqrt (by norm_num), div_eq_iff (pow_ne_zero 2 (dist_ne_zero.mpr gd))]
  exact mul_left_cancel₀ hr.ne' power.symm

/-- A third point on the circle cannot lie on a chord line. -/
lemma off_chord (hx : X ∈ ω) (hy : Y ∈ ω) (hz : Z ∈ ω) (xy : X ≠ Y) (xz : X ≠ Z) :
    X ∉ line[ℝ, Y, Z] := by
  intro h
  exact mul_ne_zero (dist_ne_zero.mpr xy) (dist_ne_zero.mpr xz)
    (Sphere.mul_dist_eq_zero_of_mem_sphere h hy hz hx)

/-- The proof uses only $MA=MB$ from the arc condition. It works for
either arc midpoint and does not require a choice of cyclic orientation. -/
public theorem solution (circle : Concyclic ({A, B, C, D, E, M} : Set Point))
    (distinct : [A, B, C, D, E, M].Nodup) (right : ∠ D A B = π / 2)
    (feb : F ∈ line[ℝ, E, B]) (fac : F ∈ line[ℝ, A, C])
    (gce : G ∈ line[ℝ, C, E]) (gbd : G ∈ line[ℝ, B, D])
    (mid : dist M A = dist M B)
    (fg : line[ℝ, F, G] ∥ line[ℝ, D, E]) (cm : line[ℝ, C, M] ∥ line[ℝ, D, E]) :
    dist G E / dist G D = Real.sqrt 2 := by
  obtain ⟨ω, onCircle⟩ := cospherical_iff_exists_sphere.mp circle.1
  simp only [Set.insert_subset_iff, Set.singleton_subset_iff, Sphere.mem_coe] at onCircle
  obtain ⟨ha, hb, hc, hd, he, hm⟩ := onCircle
  simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
    ← ne_eq] at distinct
  obtain ⟨⟨ab, ac, ad, _, am⟩, ⟨bc, _, be, bm⟩, ⟨cd, ce, cm'⟩, ⟨de, _⟩, _⟩ := distinct
  -- The lines of the diagonals meet away from the vertices.
  have fb := ne_of_mem_of_not_mem fac (off_chord hb ha hc ab.symm bc)
  have coff := off_chord hc he hb ce bc.symm
  have fc := ne_of_mem_of_not_mem feb coff
  have gd := ne_of_mem_of_not_mem gce (off_chord hd hc he cd.symm de)
  have ge := ne_of_mem_of_not_mem gbd (off_chord he hb hd be.symm de.symm)
  have lineFB := affineSpan_pair_eq_of_left_mem_of_ne feb fb
  have triangle : ¬ Collinear ℝ ({B, C, F} : Set Point) := by
    intro col
    rw [← lineFB] at coff
    exact coff (col.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) fb)
  -- The bisector at C is perpendicular to BF.
  have diam := Sphere.isDiameter_of_angle_eq_pi_div_two hd ha hb ad.symm ab right
  have rightF := right_at_f ((Sphere.thales_theorem diam).mpr he) de be lineFB fg
  have bis := bisector ha hb hc hm ab ac bc am bm cm' mid fac fc
  have iso := isosceles triangle cm'.symm bis (fg.trans cm.symm) rightF
  -- Combine the projected ratios with the power of G.
  have power := (Sphere.mul_dist_eq_abs_power gbd hb hd).trans
    (Sphere.mul_dist_eq_abs_power gce hc he).symm
  exact ratio_from_power gd power (secant_ratios fb iso rightF fg gbd gce gd ge)

end Bariz.Turkey.JTST2025.P7
