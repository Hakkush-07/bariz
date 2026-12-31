module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Sphere.Tangent

import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Turkey Mathematical Olympiad 2024, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3463945p33476786) ·
[Author's solution](https://hakan-karakus.com/problems#2024-turkiye-national-p2)

## Restatement

In an acute triangle $ABC$ with orthocenter $H$, let $D,E,F$ be the feet of the
altitudes from $A,B,C$, respectively. A circle tangent to $(DEF)$ at $D$ meets
the line $EF$ at two points $P,Q$. The lines $PH,QH$ meet $(BHC)$ again at
$R,S$, respectively. Let $T$ lie on $BC$ with $AT \perp EF$.
Prove that $R,S,D,T$ are concyclic.

## Solution

Let $X=AD\cap EF$ and $K=EF\cap BC$. Since $DX$ and $DK$ are the internal and external
bisectors of $\angle EDF$, we have $(K,X;F,E)=-1$.

![Harmonic projection from H onto (BHC)](../../../../static/figures/mo2024-p2.png)

**Claim.** We also have $(K,X;P,Q)=-1$.

*Proof.* Let $W$ be the midpoint of $KX$. Since $\angle KDX=90^\circ$ and
$(K,X;F,E)=-1$, we have, using directed lengths,

$$
WE\cdot WF=WK^2=WD^2.
$$

Hence $WD$ is tangent to $(DEF)$ at $D$. By hypothesis it is also tangent to $(DPQ)$,
so $WP\cdot WQ=WD^2=WK^2$, which proves the claim. $\square$

Let $HX$ and $HK$ meet $\omega=(BHC)$ again at $Z$ and $N$, respectively. Projecting
the two harmonic ranges from $H$ onto $\omega$, we obtain

$$
(N,Z;C,B)=(N,Z;R,S)=-1.
$$

Hence the tangents to $\omega$ at $N$ and $Z$ meet on both $BC$ and $RS$. Denote their
intersection by $L$.

Now $Z$ is the reflection of $A$ in $BC$, since reflecting $H$ in $BC$ gives a point
on $(ABC)$. Thus $LA$ is tangent to $(ABC)$ at $A$, and so $LA\parallel EF$. Hence
$\angle LAT=90^\circ$. Since $AD\perp LT$, we have

$$
LD\cdot LT=LA^2=LZ^2=LR\cdot LS.
$$

It follows that $R,S,D,T$ are concyclic.

If an auxiliary intersection is at infinity, the result follows by continuity, varying
the triangle and keeping the signed ratio of the radii of the tangent circles fixed.
$\square$

## Formalization

Take $H$ as origin and use lower-case letters for position vectors. Write
$x^2=x\cdot x$. The altitudes give $a\cdot b=b\cdot c=c\cdot a=g$. Set
$v=b+c-a$ and $n=d^2$. For $X$ on $BC$ we have $a\cdot x=g$ and $d\cdot x=n$.
In particular $v\cdot d=2n-g$, and $g-n=(b-d)\cdot(c-d)<0$.

At $E$ we have $a\cdot e=c\cdot e=e^2$ and $b\cdot e=g$, so $v\cdot e=g$.
Likewise $v\cdot f=g$. Substituting the defining points gives
$$
\begin{aligned}
EF    &\quad v\cdot x=g, \\
(BHC) &\quad x^2=v\cdot x, \\
(DEF) &\quad x^2=(a+v/2)\cdot x-g/2.
\end{aligned}
$$

Let $O$ be the center of $(DEF)$. By tangency the center of $(DPQ)$ is
$D+k(O-D)$ with $k\ne1$. Since both circles pass through $D$, the equation
of $(DPQ)$ is obtained by weighting the equations of $(DEF)$ and the point
circle $(x-d)^2=0$ by $k$ and $1-k$. On $EF$ this gives
$$
p^2=(1-k)(2d\cdot p-n)+k\,a\cdot p.
$$
Write $r=\lambda p$. Since $r^2=v\cdot r=\lambda g$ and $\lambda\ne0$,
we get $\lambda p^2=g$. Multiplying the preceding equation by $\lambda g$
shows that $R$ satisfies the following equation. The same argument applies to $S$.
$$
\Phi(x)=(1-k)(nx^2-2g\,d\cdot x)-kg\,a\cdot x+g^2=0.
$$

Since $R,S$ lie on $(BHC)$, we can add any multiple of $x^2-v\cdot x$.
At $D$ this expression equals $g-n$, while $\Phi(d)=(1-k)(n-g)^2$.
Thus $R,S,D$ all satisfy
$$
\Phi(x)+(1-k)(n-g)(x^2-v\cdot x)=0.
$$
Its quadratic coefficient is $(1-k)(2n-g)\ne0$. Finally, $t-a$ and $v$ are
both perpendicular to $EF$. Taking their scalar products with $d$ and $t$ gives
$(n-g)v\cdot t=(2n-g)(t^2-g)$. Substituting this together with $a\cdot t=g$
and $d\cdot t=n$ shows that $T$ lies on the same circle.
-/

open EuclideanGeometry
open scoped Affine RealInnerProductSpace EuclideanSpace

namespace Bariz.Turkey.MO2024.P2

public abbrev Point := EuclideanSpace ℝ (Fin 2)

/-- The three feet lie strictly inside their sides since the triangle is acute.
Here $D$ is the foot from $A$ and the altitude passes through $H$. -/
public structure Altitude (A B C H D : Point) : Prop where
  foot : Sbtw ℝ B D C
  perpendicular : ⟪A - D, C - B⟫ = 0
  through : H ∈ line[ℝ, A, D]

/-- The circles are distinct and can touch externally or internally in either order. -/
public structure TangentAt (ω Γ : Sphere Point) (D : Point) : Prop where
  distinct : ω ≠ Γ
  touch : ω.IsExtTangentAt Γ D ∨ ω.IsIntTangentAt Γ D ∨ Γ.IsIntTangentAt ω D

/-- Given $H$ on the circle, $R$ is its other intersection with the line $HP$. -/
public structure SecondIntersection (σ : Sphere Point) (H P R : Point) : Prop where
  onLine : R ∈ line[ℝ, H, P]
  onCircle : R ∈ σ
  different : R ≠ H

variable {A B C D E F H P Q R S T X Y Z : Point} {ω Γ σ : Sphere Point}

/-! ### Coordinates with origin at the orthocenter -/

/-- A linear equation holding at two points holds along the whole line. -/
lemma along_line {v : Point} {g : ℝ} (h : X ∈ line[ℝ, Y, Z])
    (hy : ⟪v, Y - H⟫ = g) (hz : ⟪v, Z - H⟫ = g) : ⟪v, X - H⟫ = g := by
  obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp h
  rw [AffineMap.lineMap_apply_module, inner_sub_right, inner_add_right,
    real_inner_smul_right, real_inner_smul_right]
  rw [inner_sub_right] at hy hz
  linear_combination (1 - t) * hy + t * hz

/-- The projections onto the altitude agree at both endpoints of the opposite side. -/
lemma Altitude.projections (h : Altitude A B C H D) :
    ⟪A - H, B - H⟫ = ⟪A - H, C - H⟫ ∧
    ⟪A - H, D - H⟫ = ⟪A - H, B - H⟫ ∧
    ⟪D - H, B - H⟫ = ⟪D - H, D - H⟫ ∧
    ⟪D - H, C - H⟫ = ⟪D - H, D - H⟫ := by
  have same : ⟪C - B, A - H⟫ = ⟪C - B, D - H⟫ := by
    rw [← sub_eq_zero, ← inner_sub_right, sub_sub_sub_cancel_right, real_inner_comm]
    exact h.perpendicular
  have ha := along_line h.through rfl same.symm
  rw [sub_self, inner_zero_right] at ha
  have hd := ha.trans same
  rw [real_inner_comm, ← sub_sub_sub_cancel_right C B H, inner_sub_right] at ha hd
  have ea : ⟪A - H, B - H⟫ = ⟪A - H, C - H⟫ := by linarith
  have ed : ⟪D - H, B - H⟫ = ⟪D - H, C - H⟫ := by linarith
  have dd := along_line h.foot.wbtw.mem_affineSpan rfl ed.symm
  exact ⟨ea, along_line h.foot.wbtw.mem_affineSpan rfl ea.symm, dd.symm,
    ed.symm.trans dd.symm⟩

lemma opposite_rays (h : Sbtw ℝ B D C) : ⟪B - D, C - D⟫ < 0 := by
  have hb := sub_ne_zero.mpr h.left_ne
  have hc := sub_ne_zero.mpr h.right_ne
  have angle := angle_eq_pi_iff_sbtw.mpr h
  rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub] at angle
  rw [(InnerProductGeometry.inner_eq_neg_mul_norm_iff_angle_eq_pi hb hc).mpr angle]
  exact neg_neg_of_pos (mul_pos (norm_pos_iff.mpr hb) (norm_pos_iff.mpr hc))

/-- Write $g=b\cdot c$ and $n=d^2$. Then $g-n=(b-d)\cdot(c-d)<0$. -/
lemma base_inequality (h : Altitude A B C H D) :
    ⟪B - H, C - H⟫ < ⟪D - H, D - H⟫ := by
  obtain ⟨_, _, db, dc⟩ := h.projections
  have neg := opposite_rays h.foot
  rw [← sub_sub_sub_cancel_right B D H, ← sub_sub_sub_cancel_right C D H,
    inner_sub_left, inner_sub_right _ (C - H) (D - H), inner_sub_right _ (C - H) (D - H),
    real_inner_comm (D - H) (B - H), db, dc, sub_self, sub_zero, sub_neg] at neg
  exact neg

/-! ### Circle equations -/

/-- After dropping the constant term, the equation of a circle with doubled center $u$. -/
noncomputable def value (u x : Point) : ℝ := ⟪x, x⟫ - ⟪u, x⟫

lemma equal_distance (H O X Y : Point) :
    dist X O = dist Y O ↔
      value ((2 : ℝ) • (O - H)) (X - H) = value ((2 : ℝ) • (O - H)) (Y - H) := by
  have sq (Z : Point) : dist Z O ^ 2 =
      value ((2 : ℝ) • (O - H)) (Z - H) + ⟪O - H, O - H⟫ := by
    rw [dist_eq_norm, ← sub_sub_sub_cancel_right Z O H, ← real_inner_self_eq_norm_sq,
      inner_sub_left, inner_sub_right _ (Z - H) (O - H), inner_sub_right _ (Z - H) (O - H),
      real_inner_comm (O - H) (Z - H),
      value, real_inner_smul_left]
    ring
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, sq, sq, add_left_inj]

/-- Three distinct points determine the circle, so they suffice to identify its center. -/
lemma identify_center {u : Point} {q : ℝ} (hX : X ∈ ω) (hY : Y ∈ ω) (hZ : Z ∈ ω)
    (xy : X ≠ Y) (zx : Z ≠ X) (zy : Z ≠ Y)
    (vx : value u (X - H) = q) (vy : value u (Y - H) = q) (vz : value u (Z - H) = q) :
    (2 : ℝ) • (ω.center - H) = u := by
  let O := (2⁻¹ : ℝ) • u + H
  have ho : (2 : ℝ) • (O - H) = u := by
    simp [O, smul_smul]
  let s : Sphere Point := ⟨O, dist X O⟩
  have mem (W : Point) (hw : value u (W - H) = q) : W ∈ s := by
    change dist W O = dist X O
    rwa [equal_distance H, ho, vx]
  have eq : ω = s := by
    by_contra ne
    exact (eq_of_mem_sphere_of_mem_sphere_of_finrank_eq_two (Fact.out : Module.finrank ℝ Point = 2)
      ne xy hX hY hZ (mem X vx) (mem Y vy) (mem Z vz)).elim zx zy
  rw [eq]
  exact ho

/-! ### The line $EF$ and the two circumcircles -/

variable {v : Point} {g n k : ℝ}

/-- Dot products from the three altitudes, with $v=b+c-a$, $g=b\cdot c$, $n=d^2$. -/
structure Frame (A B C D E F H v : Point) (g n : ℝ) : Prop where
  lt : g < n
  dd : ⟪D - H, D - H⟫ = n
  vd : ⟪v, D - H⟫ = 2 * n - g
  base : ∀ X ∈ line[ℝ, B, C], ⟪A - H, X - H⟫ = g ∧ ⟪D - H, X - H⟫ = n
  ef : ∀ X ∈ line[ℝ, E, F], ⟪v, X - H⟫ = g
  atB : value v (B - H) = 0
  atC : value v (C - H) = 0
  atE : ⟪A - H, E - H⟫ = ⟪E - H, E - H⟫
  atF : ⟪A - H, F - H⟫ = ⟪F - H, F - H⟫

lemma coordinates (hd : Altitude A B C H D) (he : Altitude B A C H E)
    (hf : Altitude C A B H F) :
    Frame A B C D E F H (B - H + (C - H) - (A - H)) ⟪B - H, C - H⟫ ⟪D - H, D - H⟫ := by
  obtain ⟨ab, ad, db, dc⟩ := hd.projections
  obtain ⟨ba, be, ea, ec⟩ := he.projections
  obtain ⟨ca, cf, fa, fb⟩ := hf.projections
  rw [real_inner_comm (A - H) (B - H)] at ba be
  rw [real_inner_comm (A - H) (C - H), real_inner_comm (B - H) (C - H)] at ca
  rw [real_inner_comm (A - H) (C - H)] at cf
  let v := B - H + (C - H) - (A - H)
  have ve : ⟪v, E - H⟫ = ⟪B - H, C - H⟫ := by
    unfold v
    rw [inner_sub_left, inner_add_left, be, real_inner_comm (E - H) (C - H),
      real_inner_comm (E - H) (A - H), ec, ea, ba]
    ring
  have vf : ⟪v, F - H⟫ = ⟪B - H, C - H⟫ := by
    unfold v
    rw [inner_sub_left, inner_add_left, cf, real_inner_comm (F - H) (B - H),
      real_inner_comm (F - H) (A - H), fb, fa, ca]
    ring
  refine ⟨base_inequality hd, rfl, ?_, ?_, fun _ hx => along_line hx ve vf, ?_, ?_,
    (real_inner_comm _ _).trans ea, (real_inner_comm _ _).trans fa⟩
  · rw [inner_sub_left, inner_add_left, real_inner_comm (D - H) (B - H),
      real_inner_comm (D - H) (C - H), db, dc]
    linarith
  · exact fun _ hx => ⟨along_line hx ba ca, along_line hx db dc⟩
  · rw [value, inner_sub_left _ (A - H), inner_add_left, real_inner_comm (B - H) (C - H), ba]
    ring
  · rw [value, inner_sub_left _ (A - H), inner_add_left, ca]
    ring

section

variable (f : Frame A B C D E F H v g n)
include f

lemma Frame.base_circle (hd : Altitude A B C H D)
    (hb : B ∈ σ) (hh : H ∈ σ) (hc : C ∈ σ) (hx : X ∈ σ) :
    ⟪X - H, X - H⟫ = ⟪v, X - H⟫ := by
  have off (Y : Point) (hy : Y ∈ line[ℝ, B, C]) : H ≠ Y := by
    rintro rfl
    obtain ⟨ha, hd'⟩ := f.base H hy
    simp only [sub_self, inner_zero_right] at ha hd'
    exact f.lt.ne (ha.symm.trans hd')
  have zero : value v (H - H) = 0 := by simp [value]
  have center := identify_center hb hc hh hd.foot.left_ne_right
    (off B (left_mem_affineSpan_pair ℝ B C)) (off C (right_mem_affineSpan_pair ℝ B C))
    f.atB f.atC zero
  have eq := (equal_distance H σ.center X H).mp (dist_center_eq_dist_center_of_mem_sphere hx hh)
  rw [center, zero] at eq
  exact sub_eq_zero.mp eq

lemma Frame.off_ef (hx : X ∈ line[ℝ, E, F]) : D ≠ X := by
  rintro rfl
  linarith only [f.vd, f.ef D hx, f.lt]

lemma Frame.nine_point_center (hd : Altitude A B C H D) (hef : E ≠ F)
    (hD : D ∈ ω) (hE : E ∈ ω) (hF : F ∈ ω) :
    (2 : ℝ) • (ω.center - H) = (A - H) + (2⁻¹ : ℝ) • v := by
  apply identify_center (q := -g / 2) hE hF hD hef
    (f.off_ef (left_mem_affineSpan_pair ℝ E F)) (f.off_ef (right_mem_affineSpan_pair ℝ E F))
  · rw [value, inner_add_left, real_inner_smul_left, f.atE,
      f.ef E (left_mem_affineSpan_pair ℝ E F)]
    ring
  · rw [value, inner_add_left, real_inner_smul_left, f.atF,
      f.ef F (right_mem_affineSpan_pair ℝ E F)]
    ring
  · rw [value, inner_add_left, real_inner_smul_left, f.vd, f.dd,
      (f.base D hd.foot.wbtw.mem_affineSpan).1]
    ring

end

/-! ### The tangent circle and its two secants through $H$ -/

/-- The center of the tangent circle is $D+k(O-D)$, where $O$ is the center of
$(DEF)$. Distinct circles give $k \ne 1$. -/
lemma TangentAt.centers (h : TangentAt ω Γ D) (he : E ∈ ω) (hne : D ≠ E) :
    D ∈ ω ∧ D ∈ Γ ∧ ∃ k : ℝ, k ≠ 1 ∧ AffineMap.lineMap D ω.center k = Γ.center := by
  have contact : D ∈ ω ∧ D ∈ Γ ∧ Collinear ℝ ({D, ω.center, Γ.center} : Set Point) := by
    rcases h.touch with ext | int | int
    · refine ⟨ext.mem_left, ext.mem_right, ?_⟩
      rw [Set.insert_comm]
      exact ext.wbtw.collinear
    · refine ⟨int.mem_left, int.mem_right, ?_⟩
      exact int.wbtw.symm.collinear
    · refine ⟨int.mem_right, int.mem_left, ?_⟩
      rw [Set.pair_comm]
      exact int.wbtw.symm.collinear
  obtain ⟨hd, hd', col⟩ := contact
  have ne := Sphere.ne_center_of_mem_of_mem_of_ne hd he hne
  have mem : Γ.center ∈ line[ℝ, D, ω.center] :=
    col.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) ne
  obtain ⟨k, hk⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp mem
  refine ⟨hd, hd', k, ?_, hk⟩
  rintro rfl
  rw [AffineMap.lineMap_apply_one] at hk
  exact (Sphere.center_ne_iff_ne_of_mem hd hd').mpr h.distinct hk

section

variable (f : Frame A B C D E F H v g n)
include f

/-- For $P$ on $EF$, the equation of the tangent circle simplifies to a weighted
combination of the equations of the point circle at $D$ and the nine-point circle. -/
lemma Frame.tangent_equation (hd : Altitude A B C H D) (hef : E ≠ F)
    (hE : E ∈ ω) (hF : F ∈ ω) (ht : TangentAt ω Γ D) :
    ∃ k : ℝ, k ≠ 1 ∧ ∀ P ∈ line[ℝ, E, F], P ∈ Γ →
      ⟪P - H, P - H⟫ = (1 - k) * (2 * ⟪D - H, P - H⟫ - n) + k * ⟪A - H, P - H⟫ := by
  have hDE := f.off_ef (left_mem_affineSpan_pair ℝ E F)
  obtain ⟨hD, hD', k, hk, center⟩ := ht.centers hE hDE
  have homothety : (2 : ℝ) • (Γ.center - H) =
      (1 - k) • ((2 : ℝ) • (D - H)) + k • ((A - H) + (2⁻¹ : ℝ) • v) := by
    rw [← f.nine_point_center hd hef hD hE hF, ← center, AffineMap.lineMap_apply_module]
    module
  refine ⟨k, hk, ?_⟩
  intro P hp hp'
  have eq := (equal_distance H Γ.center P D).mp (dist_center_eq_dist_center_of_mem_sphere hp' hD')
  rw [homothety] at eq
  simp only [value, inner_add_left, real_inner_smul_left, f.ef P hp, f.vd, f.dd,
    (f.base D hd.foot.wbtw.mem_affineSpan).1] at eq
  linear_combination eq

/-- From $r=\lambda p$ and the circle equation $r^2=v\cdot r$ we obtain
$\lambda p^2=g$. The same argument applies on the other secant. -/
lemma Frame.secant (hd : Altitude A B C H D) (hb : B ∈ σ) (hh : H ∈ σ) (hc : C ∈ σ)
    (hp : P ∈ line[ℝ, E, F]) (hr : SecondIntersection σ H P R) :
    ∃ l : ℝ, R - H = l • (P - H) ∧ l * ⟪P - H, P - H⟫ = g := by
  obtain ⟨l, hl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hr.onLine
  have lineEq : R - H = l • (P - H) := by
    rw [← hl, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_sub_cancel_right]
  have ne : l ≠ 0 := by
    rintro rfl
    rw [zero_smul] at lineEq
    exact hr.different (sub_eq_zero.mp lineEq)
  have eq := f.base_circle hd hb hh hc hr.onCircle
  rw [lineEq, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, f.ef P hp] at eq
  exact ⟨l, lineEq, mul_left_cancel₀ ne eq⟩

/-- Since $v$ and $AT$ are both perpendicular to $EF$, their scalar products
with $d$ and $t$ are proportional. This also works if $T=D$. -/
lemma Frame.perpendicular (hd : Altitude A B C H D) (hef : E ≠ F)
    (ht : T ∈ line[ℝ, B, C]) (perp : ⟪T - A, F - E⟫ = 0) :
    (n - g) * ⟪v, T - H⟫ = (2 * n - g) * (⟪T - H, T - H⟫ - g) := by
  have normal : ⟪F - E, v⟫ = 0 := by
    rw [real_inner_comm, ← sub_sub_sub_cancel_right F E H, inner_sub_right,
      f.ef F (right_mem_affineSpan_pair ℝ E F), f.ef E (left_mem_affineSpan_pair ℝ E F), sub_self]
  have ne : v ≠ 0 := by
    intro hv
    have eq := f.vd
    rw [hv, inner_zero_left] at eq
    linarith only [eq, f.lt, f.dd, (real_inner_self_nonneg (x := D - H))]
  rw [real_inner_comm] at perp
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp
    (Submodule.mem_span_singleton_of_inner_eq_zero_of_inner_eq_zero
      (sub_ne_zero.mpr hef.symm) ne perp normal)
  obtain ⟨at', dt⟩ := f.base T ht
  have rd : ⟪T - A, D - H⟫ = n - g := by
    rw [← sub_sub_sub_cancel_right T A H, inner_sub_left, real_inner_comm (D - H) (T - H),
      dt, (f.base D hd.foot.wbtw.mem_affineSpan).1]
  have rt : ⟪T - A, T - H⟫ = ⟪T - H, T - H⟫ - g := by
    rw [← sub_sub_sub_cancel_right T A H, inner_sub_left, at']
  rw [← hr, real_inner_smul_left, f.vd] at rd
  rw [← hr, real_inner_smul_left] at rt
  rw [← rd, ← rt]
  ring

end

/-! ### A circle through all four points -/

/-- Combine the equation obtained on the two secants with the equation of $(BHC)$
so that the resulting circle passes through $D$. -/
noncomputable def pencil (a d v : Point) (g n k : ℝ) (x : Point) : ℝ :=
  (1 - k) * ((2 * n - g) * ⟪x, x⟫ - (n - g) * ⟪v, x⟫ - 2 * g * ⟪d, x⟫) -
    k * g * ⟪a, x⟫ + g ^ 2

section

variable (f : Frame A B C D E F H v g n)
include f

lemma Frame.on_secant (hd : Altitude A B C H D) (hb : B ∈ σ) (hh : H ∈ σ) (hc : C ∈ σ)
    (hp : P ∈ line[ℝ, E, F]) (hr : SecondIntersection σ H P R)
    (eq : ⟪P - H, P - H⟫ = (1 - k) * (2 * ⟪D - H, P - H⟫ - n) + k * ⟪A - H, P - H⟫) :
    pencil (A - H) (D - H) v g n k (R - H) = 0 := by
  obtain ⟨l, lineEq, scale⟩ := f.secant hd hb hh hc hp hr
  rw [pencil, ← f.base_circle hd hb hh hc hr.onCircle, lineEq, real_inner_smul_left,
    real_inner_smul_right, scale, real_inner_smul_right, real_inner_smul_right]
  linear_combination g * l * eq - g * scale

lemma Frame.on_base (k : ℝ) (hx : X ∈ line[ℝ, B, C])
    (ratio : (n - g) * ⟪v, X - H⟫ = (2 * n - g) * (⟪X - H, X - H⟫ - g)) :
    pencil (A - H) (D - H) v g n k (X - H) = 0 := by
  obtain ⟨ax, dx⟩ := f.base X hx
  rw [pencil, ratio, ax, dx]
  ring

end

/-- The quadratic coefficient is nonzero. Completing the square gives a genuine circle. -/
lemma common_circle (h : g < n) (hn : 0 ≤ n) (hk : k ≠ 1)
    (hR : pencil (A - H) (D - H) v g n k (R - H) = 0)
    (hS : pencil (A - H) (D - H) v g n k (S - H) = 0)
    (hD : pencil (A - H) (D - H) v g n k (D - H) = 0)
    (hT : pencil (A - H) (D - H) v g n k (T - H) = 0) :
    Concyclic ({R, S, D, T} : Set Point) := by
  let c := (1 - k) * (2 * n - g)
  have hc : c ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hk.symm) (by linarith)
  let u := (1 - k) • ((n - g) • v + (2 * g) • (D - H)) + (k * g) • (A - H)
  let O := (2 * c)⁻¹ • u + H
  have center : c • ((2 : ℝ) • (O - H)) = u := by
    rw [show O - H = (2 * c)⁻¹ • u by simp [O], smul_smul, smul_smul,
      mul_comm c 2, mul_inv_cancel₀ (mul_ne_zero (by norm_num) hc), one_smul]
  have eq (X : Point) (hx : pencil (A - H) (D - H) v g n k (X - H) = 0) :
      c * value ((2 : ℝ) • (O - H)) (X - H) = -(g ^ 2) := by
    rw [value, mul_sub, ← real_inner_smul_left ((2 : ℝ) • (O - H)), center]
    simp only [u, c, inner_add_left, real_inner_smul_left]
    unfold pencil at hx
    linear_combination hx
  refine ⟨⟨O, dist D O, ?_⟩, coplanar_of_fact_finrank_eq_two _⟩
  intro X hx
  rw [equal_distance H]
  apply mul_left_cancel₀ hc
  rw [eq D hD]
  apply eq
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact hR
  · exact hS
  · exact hD
  · exact hT

/-- The circles $ω=(DEF)$ and $Γ=(DPQ)$ touch at $D$. The second intersections
of $HP$ and $HQ$ with $σ=(BHC)$ lie on a circle with $D$ and $T$. -/
public theorem solution
    (hd : Altitude A B C H D) (he : Altitude B A C H E) (hf : Altitude C A B H F)
    (hE : E ∈ ω) (hF : F ∈ ω) (tangent : TangentAt ω Γ D)
    (hp : P ∈ line[ℝ, E, F]) (hq : Q ∈ line[ℝ, E, F]) (hpq : P ≠ Q)
    (hP : P ∈ Γ) (hQ : Q ∈ Γ)
    (hb : B ∈ σ) (hh : H ∈ σ) (hc : C ∈ σ)
    (hr : SecondIntersection σ H P R) (hs : SecondIntersection σ H Q S)
    (ht : T ∈ line[ℝ, B, C]) (perp : ⟪T - A, F - E⟫ = 0) :
    Concyclic ({R, S, D, T} : Set Point) := by
  have hef : E ≠ F := by
    rintro rfl
    simp only [Set.pair_eq_singleton, AffineSubspace.mem_affineSpan_singleton] at hp hq
    exact hpq (hp.trans hq.symm)
  have f := coordinates hd he hf
  obtain ⟨k, hk, onEF⟩ := f.tangent_equation hd hef hE hF tangent
  apply common_circle f.lt real_inner_self_nonneg hk
  · exact f.on_secant hd hb hh hc hp hr (onEF P hp hP)
  · exact f.on_secant hd hb hh hc hq hs (onEF Q hq hQ)
  · apply f.on_base k hd.foot.wbtw.mem_affineSpan
    rw [f.vd]
    ring
  · exact f.on_base k ht (f.perpendicular hd hef ht perp)

end Bariz.Turkey.MO2024.P2
