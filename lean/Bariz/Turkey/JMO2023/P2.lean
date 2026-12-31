module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Euclidean.Circumcenter
public import Mathlib.Geometry.Euclidean.Incenter.Basic

import Mathlib.Geometry.Euclidean.Angle.Incenter
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Turkey Junior Mathematical Olympiad 2023, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3222138p29485860)

## Restatement

Let $ABCD$ be a cyclic quadrilateral. Let $I,J$ be the incenters of triangles
$BAD,CAD$, respectively. The perpendicular to $BD$ through $I$ and the
perpendicular to $AC$ through $J$ meet at $K$. Prove that $KI=KJ$.

## Solution

Let $M$ be the midpoint of the arc $AD$ not containing $B,C$. Then $B,I,M$
are collinear, as are $C,J,M$, and $MI=MA=MD=MJ$ by the incenter lemma.

Take the circumcircle as the unit circle in the complex plane, with $M=1$.
Write $u=I-1$, $v=J-1$, $x=K-I$ and $y=K-J$. Since $u$ is parallel to $B-1$
and $v$ is parallel to $C-1$, we have
$$
u=-B\bar u,\qquad v=-C\bar v.
$$
Using $u\bar u=v\bar v$, we get
$$
(x-y)^2=(v-u)^2=BC(\bar v-\bar u)^2=BC(\bar x-\bar y)^2.
$$
On the other hand, the two perpendicularities give
$x=BD\bar x$ and $y=CA\bar y$. Substituting these and using $AD=1$ gives
$$
(BD-CA)(|x|^2-|y|^2)=0.
$$
The diagonals are not parallel, so $BD\ne CA$ and $KI=KJ$. $\square$
-/

open EuclideanGeometry
open scoped ComplexConjugate RealInnerProductSpace Affine

namespace Bariz.Turkey.JMO2023.P2

variable {A B C D I J K : ℂ}

/-- Normalize the circumcircle to the unit circle with AD vertical.
The two remaining vertices lie to the left of AD. -/
@[expose] public def Inscribed (B A D I : ℂ) : Prop :=
  B.re < A.re ∧ ∃ t : Affine.Triangle ℝ ℂ,
    t.points 0 = B ∧ t.points 1 = A ∧ t.points 2 = D ∧
    t.circumsphere = ⟨0, 1⟩ ∧ t.incenter = I

lemma unit {X : ℂ} (h : X ∈ (⟨0, 1⟩ : Sphere ℂ)) : X * conj X = 1 := by
  have hx : ‖X‖ = 1 := by simpa [mem_sphere] using h
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hx]
  norm_num

/-- The bisector crosses AD before reaching the circle again. -/
lemma other_side (t : Affine.Triangle ℝ ℂ) :
    line[ℝ, t.points 1, t.points 2].SOppSide (t.points 0) (t.southPole 0) := by
  have h := Sphere.sOppSide_faceOpposite_secondInter_of_mem_interior (sx := t) (i := 0)
    (t.mem_circumsphere 0) (fun j => (mem_sphere.mp (t.mem_circumsphere j)).le)
    t.incenter_mem_interior
  have he : Set.range (t.faceOpposite 0).points = {t.points 1, t.points 2} := by
    rw [Affine.Simplex.range_faceOpposite_points,
      show ({0}ᶜ : Set (Fin 3)) = {1, 2} by ext i; fin_cases i <;> simp]
    simp
  rw [he] at h
  exact h

lemma pole {M : ℂ} (ha : D = conj A) (hd : A ≠ D)
    (onA : A ∈ (⟨0, 1⟩ : Sphere ℂ)) (left : B.re < A.re) (opp : line[ℝ, A, D].SOppSide B M)
    (bis : dist M A = dist M D) (onM : M ∈ (⟨0, 1⟩ : Sphere ℂ)) : M = 1 := by
  subst D
  have ai : A.im ≠ 0 := fun h => hd (Complex.ext rfl (by simp [h]))
  have eq := congrArg (fun x : ℝ => x ^ 2) bis
  simp only [dist_eq_norm, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im] at eq
  have mi : M.im = 0 := by
    apply mul_right_cancel₀ ai
    linarith
  have hm : ‖M‖ = 1 := by simpa [mem_sphere] using onM
  have sq : M.re ^ 2 = 1 := by
    have h := Complex.normSq_eq_norm_sq M
    rw [hm, Complex.normSq_apply, mi] at h
    nlinarith
  obtain ⟨X, hX, bt⟩ := opp.exists_sbtw
  obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hX
  obtain ⟨s, hs, hsX⟩ := bt.mem_image_Ioo
  have h := congrArg Complex.re (hr.trans hsX.symm)
  simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, Complex.real_smul,
    Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.sub_re, Complex.conj_re] at h
  have gt : A.re < M.re := by
    by_contra! le
    nlinarith [mul_nonneg hs.1.le (sub_nonneg.mpr le),
      mul_pos (sub_pos.mpr hs.2) (sub_pos.mpr left)]
  have ha' : ‖A‖ = 1 := by simpa [mem_sphere] using onA
  have hlow := (abs_le.mp ((Complex.abs_re_le_norm A).trans ha'.le)).1
  apply Complex.ext
  · simp only [Complex.one_re]
    nlinarith
  · exact mi

lemma incenter (h : Inscribed B A D I) (ha : D = conj A) :
    B * conj B = 1 ∧ A * conj A = 1 ∧ D * conj D = 1 ∧
      dist 1 A = dist 1 I ∧ I - 1 = -B * conj (I - 1) := by
  obtain ⟨left, t, rfl, rfl, rfl, circ, rfl⟩ := h
  have on (i) : t.points i ∈ (⟨0, 1⟩ : Sphere ℂ) := circ ▸ t.mem_circumsphere i
  have d₁ := t.dist_southPole_point_eq_dist_southPole_incenter
    (show (0 : Fin 3) ≠ 1 by decide)
  have d₂ := t.dist_southPole_point_eq_dist_southPole_incenter
    (show (0 : Fin 3) ≠ 2 by decide)
  have hm := pole ha (t.independent.injective.ne (by decide)) (on 1) left (other_side t)
    (d₁.trans d₂.symm) (circ ▸ t.southPole_mem_circumsphere 0)
  rw [hm] at d₁
  refine ⟨unit (on 0), unit (on 1), unit (on 2), d₁, ?_⟩
  have line := t.southPole_mem_affineSpan_pair 0
  rw [hm] at line
  have hne : t.points 0 ≠ 1 := by
    have a : ‖t.points 1‖ = 1 := by simpa [mem_sphere] using on 1
    intro e
    rw [e, Complex.one_re] at left
    exact left.not_ge ((Complex.re_le_norm _).trans a.le)
  have mem : t.incenter ∈ line[ℝ, (1 : ℂ), t.points 0] := by
    rw [Set.pair_comm, affineSpan_pair_eq_of_mem_of_mem_of_ne
      (left_mem_affineSpan_pair ℝ _ _) line hne]
    exact right_mem_affineSpan_pair _ _ _
  obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp mem
  rw [← hr, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_sub_cancel_right,
    Complex.real_smul, map_mul, Complex.conj_ofReal, map_sub, map_one]
  linear_combination (r : ℂ) * unit (on 0)

lemma normal {X : ℂ} (b : B * conj B = 1) (d : D * conj D = 1)
    (ne : B ≠ D) (h : ⟪X, B - D⟫ = 0) : X = B * D * conj X := by
  rw [real_inner_eq_re_inner ℂ, RCLike.inner_apply] at h
  change ((B - D) * conj X).re = 0 at h
  have eq := Complex.add_conj ((B - D) * conj X)
  rw [map_mul, map_sub, starRingEnd_self_apply, h, mul_zero, Complex.ofReal_zero] at eq
  apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
  linear_combination -B * D * eq + D * X * b - B * X * d

lemma kite {u v x y : ℂ} (ad : A * D = 1) (cross : B * D ≠ C * A)
    (hu : u = -B * conj u) (hv : v = -C * conj v) (equal : u * conj u = v * conj v)
    (hx : x = B * D * conj x) (hy : y = C * A * conj y) (diff : x - y = v - u) :
    x * conj x = y * conj y := by
  have h : (x - y) ^ 2 = B * C * (conj x - conj y) ^ 2 := by
    rw [diff, ← map_sub, diff, map_sub]
    linear_combination (u - 2 * v - C * conj u) * hu +
      (v + 2 * B * conj u - B * conj v) * hv + (C - B) * equal
  apply mul_left_cancel₀ (sub_ne_zero.mpr cross)
  linear_combination h - (x - 2 * y + C * A * conj x) * hx -
    (y - 2 * B * D * conj x + B * D * conj y) * hy -
    B * C * (conj x - conj y) ^ 2 * ad

/-- For unit circle points, BD ≠ CA expresses that the diagonals are not parallel. -/
public theorem solution (t : Inscribed B A D I) (s : Inscribed C A D J)
    (ha : D = conj A) (cross : B * D ≠ C * A)
    (ki : ⟪K - I, B - D⟫ = 0) (kj : ⟪K - J, C - A⟫ = 0) :
    dist K I = dist K J := by
  obtain ⟨b, a, d, mi, hi⟩ := incenter t ha
  obtain ⟨c, _, _, mj, hj⟩ := incenter s ha
  have bd : B ≠ D := fun h => t.1.ne (by rw [h, ha, Complex.conj_re])
  have ca : C ≠ A := fun h => s.1.ne (by rw [h])
  have eq : (I - 1) * conj (I - 1) = (J - 1) * conj (J - 1) := by
    rw [Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq, ← dist_eq_norm, ← dist_eq_norm, dist_comm I, dist_comm J,
      mi.symm, mj.symm]
  have h := kite (ha.symm ▸ a : A * D = 1) cross hi hj eq
    (normal b d bd ki) (normal c a ca kj) (by ring)
  rw [Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
    Complex.ofReal_inj, ← dist_eq_norm, ← dist_eq_norm] at h
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp h

end Bariz.Turkey.JMO2023.P2
