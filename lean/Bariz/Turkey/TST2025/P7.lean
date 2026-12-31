module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Sphere.Tangent

import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2025, Problem 7

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3529932p34307949)

## Restatement

Two circles $\omega_1,\omega_2$ with centers $O_1,O_2$ are internally tangent to
$\omega$ at $A,B$, respectively. They meet at $X,Y$, with $X$ on the line $AB$.
The common external tangent closer to $Y$ touches $\omega_1,\omega_2$ at $K,L$.
Let $AK$ meet $\omega$ again at $P$, and let $(PKL)$ meet $\omega$ again at $S$.
Let $Q$ be the circumcenter of $AKL$ and $R=SQ\cap O_1O_2$. Prove that
$$
\frac{\overline{O_1R}}{\overline{RO_2}}=\frac{\overline{AX}}{\overline{XB}}.
$$

## Solution

We prove that $X$ and $R$ divide their segments internally in the same proportion.
The argument works for either common tangent whenever the construction is defined.

### The two homotheties

Let $O$ be the center of $\omega$. Let $a,b$ be the radii of the two smaller
circles divided by the radius of $\omega$. The homothety about $A$ taking
$\omega$ to $\omega_1$ sends $B$ to $X$. Likewise the one about $B$ sends $A$
to $X$. Thus $AX=a\,AB$, $BX=b\,AB$ and $a+b=1$.

Take $P$ as origin and denote position vectors by lowercase letters. The first
homothety sends $P$ to $K$, so $k=b(A-P)$ and $O_1-P=k+ao$. Hence $o\perp KL$.
The two centers lie on the same side of the tangent, so $O_2-P=l+bo$.
Comparing with the homothety about $B$ gives $l=a(B-P)$.

Put $w=2o\cdot k=2o\cdot l$. A circle through the origin with center $c$ has
equation $|u|^2=2c\cdot u$. Applying this to $A,B$ on $\omega$ gives
$$
|k|^2=bw,\qquad |l|^2=aw,\qquad w=b\,PA^2>0.
$$
Since $Q$ projects to the midpoint of $AK$, we have $2q\cdot k=(1+b)w$.
Then $QK=QL$ gives $2q\cdot l=(1+a)w$.

### Project onto the common chord

Write $z$ for the center of $(PKL)$ relative to $P$. Subtracting the two
circle equations gives $(o-z)\cdot s=0$. At $K,L$ we get
$$
2(o-z)\cdot k=aw,\qquad 2(o-z)\cdot l=bw.
$$
Thus $o-z\ne0$, and $W=bk-al$ is perpendicular to $o-z$, hence parallel to $s$.
For a point $U$ put $F(U)=2(U-P)\cdot W$. Since $|s|^2=2o\cdot s$, we obtain
$$
F(S)=4o\cdot W=2(b-a)w=2q\cdot W=F(Q).
$$
So $F(R)$ has this same value. Substituting the two centers and using
$KL^2=w-2k\cdot l$ gives
$$
F(O_1)-F(R)=a\,KL^2,\qquad F(O_2)-F(R)=-b\,KL^2.
$$
As $K\ne L$, these values are distinct. Since $F$ varies linearly along $O_1O_2$,
we get $R=O_1+a(O_2-O_1)$. Both ratios therefore equal $a/b$. $\square$
-/

open EuclideanGeometry
open scoped Affine RealInnerProductSpace EuclideanSpace

namespace Bariz.Turkey.TST2025.P7

public abbrev Point := EuclideanSpace ℝ (Fin 2)

/-- The two smaller circles are distinct from the outer circle. The tangent
can be either of the two common tangents. We write Γ for (PKL) and specify
its three points, and characterize the circumcenter Q by equal distances. -/
public structure Figure where
  ω : Sphere Point
  ω₁ : Sphere Point
  ω₂ : Sphere Point
  Γ : Sphere Point
  A : Point
  B : Point
  X : Point
  Y : Point
  K : Point
  L : Point
  P : Point
  S : Point
  Q : Point
  R : Point
  inside₁ : ω₁.IsIntTangentAt ω A
  inside₂ : ω₂.IsIntTangentAt ω B
  proper₁ : ω₁ ≠ ω
  proper₂ : ω₂ ≠ ω
  ab : A ≠ B
  x₁ : X ∈ ω₁
  x₂ : X ∈ ω₂
  y₁ : Y ∈ ω₁
  y₂ : Y ∈ ω₂
  xy : X ≠ Y
  onAB : X ∈ line[ℝ, A, B]
  atK : ω₁.IsTangentAt K line[ℝ, K, L]
  atL : ω₂.IsTangentAt L line[ℝ, K, L]
  kl : K ≠ L
  onAK : P ∈ line[ℝ, A, K]
  outerP : P ∈ ω
  pa : P ≠ A
  gammaP : P ∈ Γ
  gammaK : K ∈ Γ
  gammaL : L ∈ Γ
  gammaS : S ∈ Γ
  outerS : S ∈ ω
  sp : S ≠ P
  qa : dist A Q = dist K Q
  ql : dist L Q = dist K Q
  onSQ : R ∈ line[ℝ, S, Q]
  onCenters : R ∈ line[ℝ, ω₁.center, ω₂.center]

noncomputable section

variable {A B O P X Y : Point} {σ ω : Sphere Point}

/-- In coordinates based at P, equal distances to O give the usual
linear equation for a perpendicular bisector. -/
lemma bisector (P : Point) (eq : dist A O = dist B O) :
    2 * ⟪O - P, A - P⟫ - 2 * ⟪O - P, B - P⟫ =
      ⟪A - P, A - P⟫ - ⟪B - P, B - P⟫ := by
  have h := congrArg (fun d : ℝ => d ^ 2) eq
  rw [dist_eq_norm, dist_eq_norm, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    ← sub_sub_sub_cancel_right A O P, ← sub_sub_sub_cancel_right B O P] at h
  simp only [inner_sub_left _ (O - P) _, inner_sub_right _ _ (O - P),
    real_inner_comm (O - P) (A - P), real_inner_comm (O - P) (B - P)] at h
  linarith

lemma chord (hp : P ∈ σ) (hx : X ∈ σ) :
    2 * ⟪σ.center - P, X - P⟫ = ⟪X - P, X - P⟫ := by
  have eq : dist X σ.center = dist P σ.center := Eq.trans hx (Eq.symm hp)
  simpa using bisector P eq

lemma project_line (U V P W : Point) (t : ℝ) :
    2 * ⟪AffineMap.lineMap U V t - P, W⟫ =
      (1 - t) * (2 * ⟪U - P, W⟫) + t * (2 * ⟪V - P, W⟫) := by
  rw [show AffineMap.lineMap U V t - P = (1 - t) • (U - P) + t • (V - P) by
    rw [AffineMap.lineMap_apply_module]; module,
    inner_add_left, real_inner_smul_left, real_inner_smul_left]
  ring

/-- The inner circle is a dilation of the outer one about the point of
contact, with a scale strictly between zero and one. -/
lemma dilation (tangent : σ.IsIntTangentAt ω A) (proper : σ ≠ ω)
    (hx : X ∈ σ) (hy : Y ∈ σ) (ne : X ≠ Y) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1, σ.center - A = t • (ω.center - A) ∧
      σ.radius = t * ω.radius := by
  have ha : σ.center ≠ A := by
    have pos := dist_pos.mpr (Sphere.ne_center_of_mem_of_mem_of_ne hx hy ne)
    have r : dist X σ.center = σ.radius := hx
    have e : dist A σ.center = σ.radius := tangent.mem_left
    rw [r, ← e] at pos
    exact (dist_pos.mp pos).symm
  have ho := (Sphere.center_ne_iff_ne_of_mem tangent.mem_left tangent.mem_right).mpr proper
  have between : Sbtw ℝ A σ.center ω.center := ⟨tangent.wbtw.symm, ha, ho⟩
  obtain ⟨t, ht, eq⟩ := between.mem_image_Ioo
  refine ⟨t, ht, ?_, ?_⟩
  · rw [← eq, AffineMap.lineMap_apply_module]
    module
  · have left : dist A σ.center = σ.radius := tangent.mem_left
    have right : dist A ω.center = ω.radius := tangent.mem_right
    rw [← left, ← eq, dist_left_lineMap, Real.norm_eq_abs, abs_of_pos ht.1, right]

lemma contact_only {t : ℝ} (ht : t < 1) (center : σ.center - A = t • (ω.center - A))
    (innerA : A ∈ σ) (outerA : A ∈ ω) (innerX : X ∈ σ) (outerX : X ∈ ω) : X = A := by
  have h := chord innerA innerX
  rw [center, real_inner_smul_left] at h
  by_contra ne
  have pos := mul_pos (sub_pos.mpr ht) (real_inner_self_pos.mpr (sub_ne_zero.mpr ne))
  apply pos.ne'
  linear_combination -h + t * chord outerA outerX

/-- A secant through the contact point cuts both circles in the same ratio
as their radii. -/
lemma secant {t : ℝ} (center : σ.center - A = t • (ω.center - A))
    (innerA : A ∈ σ) (outerA : A ∈ ω) (outerB : B ∈ ω) (innerX : X ∈ σ)
    (onLine : X ∈ line[ℝ, A, B]) (ne : X ≠ A) :
    X - A = t • (B - A) := by
  obtain ⟨u, eq⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp onLine
  have pos : X - A = u • (B - A) := by rw [← eq, AffineMap.lineMap_apply_module]; module
  have nz := sub_ne_zero.mpr ne
  rw [pos, smul_ne_zero_iff] at nz
  have h := chord innerA innerX
  rw [pos, center, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
    real_inner_smul_right] at h
  have equal : u = t := by
    apply mul_right_cancel₀ (mul_ne_zero nz.1 (real_inner_self_pos.mpr nz.2).ne')
    linear_combination t * u * chord outerA outerB - h
  rwa [← equal]

namespace Figure

variable (f : Figure)

/-- The scale factors for the two homotheties are a and 1 − a. -/
structure Division (a : ℝ) : Prop where
  pos : 0 < a
  lt : a < 1
  divide : f.X = AffineMap.lineMap f.A f.B a
  first : f.ω₁.center - f.A = a • (f.ω.center - f.A)
  second : f.ω₂.center - f.B = (1 - a) • (f.ω.center - f.B)
  radius₁ : f.ω₁.radius = a * f.ω.radius
  radius₂ : f.ω₂.radius = (1 - a) * f.ω.radius

lemma division : ∃ a, f.Division a := by
  obtain ⟨a, ha, ca, ra⟩ := dilation f.inside₁ f.proper₁ f.x₁ f.y₁ f.xy
  obtain ⟨b, hb, cb, rb⟩ := dilation f.inside₂ f.proper₂ f.x₂ f.y₂ f.xy
  have xa : f.X ≠ f.A := by
    intro eq
    exact f.ab (contact_only hb.2 cb f.inside₂.mem_left f.inside₂.mem_right
      (eq ▸ f.x₂) f.inside₁.mem_right)
  have xb : f.X ≠ f.B := by
    intro eq
    exact f.ab.symm (contact_only ha.2 ca f.inside₁.mem_left f.inside₁.mem_right
      (eq ▸ f.x₁) f.inside₂.mem_right)
  have left := secant ca f.inside₁.mem_left f.inside₁.mem_right f.inside₂.mem_right
    f.x₁ f.onAB xa
  have right := secant cb f.inside₂.mem_left f.inside₂.mem_right f.inside₁.mem_right
    f.x₂ (by rw [Set.pair_comm]; exact f.onAB) xb
  have sum : b = 1 - a := by
    apply smul_left_injective ℝ (sub_ne_zero.mpr f.ab)
    change b • (f.A - f.B) = (1 - a) • (f.A - f.B)
    rw [← right, show f.X - f.B = f.X - f.A + (f.A - f.B) by abel, left]
    module
  rw [sum] at cb rb
  refine ⟨a, ha.1, ha.2, ?_, ca, cb, ra, rb⟩
  rw [AffineMap.lineMap_apply_module, show f.X = f.X - f.A + f.A by simp, left]
  module

/-! ### Coordinates based at P -/

def o := f.ω.center - f.P
def k := f.K - f.P
def l := f.L - f.P
def s := f.S - f.P
def q := f.Q - f.P
def z := f.Γ.center - f.P
def d := f.k - f.l
def w := 2 * ⟪f.o, f.k⟫
def W (a : ℝ) := (1 - a) • f.k - a • f.l

lemma wK : 2 * ⟪f.o, f.k⟫ = f.w := rfl
lemma d_eq : f.d = f.K - f.L := sub_sub_sub_cancel_right _ _ _
lemma d_ne : f.d ≠ 0 := f.d_eq.symm ▸ sub_ne_zero.mpr f.kl
lemma o_norm : ‖f.o‖ = f.ω.radius := by rw [o, ← dist_eq_norm, dist_comm]; exact f.outerP
lemma o_ne : f.o ≠ 0 :=
  sub_ne_zero.mpr (Sphere.ne_center_of_mem_of_mem_of_ne f.outerP f.inside₁.mem_right f.pa).symm

namespace Division

variable {f : Figure} {a : ℝ} (h : f.Division a)
include h

lemma k_eq : f.k = (1 - a) • (f.A - f.P) := by
  have ak : f.K ≠ f.A := by
    intro eq
    have onLine := f.onAK
    rw [eq, Set.pair_eq_singleton, AffineSubspace.mem_affineSpan_singleton] at onLine
    exact f.pa onLine
  have onAP : f.K ∈ line[ℝ, f.A, f.P] := by
    rw [affineSpan_pair_eq_of_right_mem_of_ne f.onAK f.pa]
    exact right_mem_affineSpan_pair ..
  have eq := secant h.first f.inside₁.mem_left f.inside₁.mem_right f.outerP
    f.atK.mem_sphere onAP ak
  rw [k, show f.K - f.P = f.K - f.A + (f.A - f.P) by abel, eq]
  module

lemma center₁ : f.ω₁.center - f.P = f.k + a • f.o := by
  rw [h.k_eq, o, ← sub_add_sub_cancel f.ω₁.center f.A f.P, h.first]
  module

lemma normal : ⟪f.d, f.o⟫ = 0 := by
  have perp := f.atK.inner_left_eq_zero_of_mem (right_mem_affineSpan_pair ℝ f.K f.L)
  have eq : f.K - f.ω₁.center = -(a • f.o) := by
    rw [← sub_sub_sub_cancel_right f.K f.ω₁.center f.P, h.center₁]
    change f.k - (f.k + a • f.o) = _
    abel
  rw [vsub_eq_sub, vsub_eq_sub, ← neg_sub f.K f.L, ← f.d_eq, eq, inner_neg_left,
    inner_neg_right, neg_neg, real_inner_smul_right] at perp
  exact (mul_eq_zero.mp perp).resolve_left h.pos.ne'

lemma centers_bound : dist f.ω₁.center f.ω₂.center ≤ ‖f.o‖ := by
  have le := dist_triangle f.ω₁.center f.X f.ω₂.center
  rw [dist_comm f.ω₁.center f.X, show dist f.X f.ω₁.center = f.ω₁.radius from f.x₁,
    show dist f.X f.ω₂.center = f.ω₂.radius from f.x₂, h.radius₁, h.radius₂] at le
  rw [f.o_norm]
  linarith

/-- Both radii to the common tangent point the same way. The opposite sign
would put the centers farther apart than the sum of the two radii. -/
lemma center₂ : f.ω₂.center - f.P = f.l + (1 - a) • f.o := by
  have perp := f.atL.inner_left_eq_zero_of_mem (left_mem_affineSpan_pair ℝ f.K f.L)
  rw [vsub_eq_sub, vsub_eq_sub, ← f.d_eq, ← neg_sub f.ω₂.center, inner_neg_right,
    neg_eq_zero] at perp
  obtain ⟨t, eq⟩ := Submodule.mem_span_singleton.mp
    (Submodule.mem_span_singleton_of_inner_eq_zero_of_inner_eq_zero f.d_ne f.o_ne perp h.normal)
  have length := congrArg norm eq
  rw [norm_smul, Real.norm_eq_abs, ← dist_eq_norm, dist_comm f.ω₂.center,
    show dist f.L f.ω₂.center = f.ω₂.radius from f.atL.mem_sphere, h.radius₂,
    ← f.o_norm] at length
  have sign := mul_right_cancel₀ (norm_pos_iff.mpr f.o_ne).ne' length
  rw [← sub_add_sub_cancel f.ω₂.center f.L f.P, ← eq, l, add_comm]
  rcases le_or_gt 0 t with pos | neg
  · rw [abs_of_nonneg pos] at sign
    rw [sign]
  · rw [abs_of_neg neg] at sign
    have sep : f.ω₁.center - f.ω₂.center = f.d + f.o := by
      rw [← sub_sub_sub_cancel_right f.ω₁.center f.ω₂.center f.P, h.center₁,
        ← sub_add_sub_cancel f.ω₂.center f.L f.P, ← eq, show t = -(1 - a) by linarith]
      change f.k + a • f.o - (-(1 - a) • f.o + f.l) = f.k - f.l + f.o
      module
    have le := h.centers_bound
    rw [dist_eq_norm, sep] at le
    have sq := pow_le_pow_left₀ (norm_nonneg _) le 2
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_add_left,
      inner_add_right, inner_add_right, real_inner_comm f.d f.o, h.normal] at sq
    linarith only [sq, real_inner_self_pos.mpr f.d_ne]

lemma l_eq : f.l = a • (f.B - f.P) := by
  have eq := h.center₂
  rw [← sub_add_sub_cancel f.ω₂.center f.B f.P, h.second, o] at eq
  rw [show f.l = (1 - a) • (f.ω.center - f.B) + (f.B - f.P) -
    (1 - a) • (f.ω.center - f.P) from (eq_sub_iff_add_eq.mpr eq.symm)]
  module

/-! ### Projections of the two contact points -/

lemma wL : 2 * ⟪f.o, f.l⟫ = f.w := by
  have eq := h.normal
  rw [d, real_inner_comm, inner_sub_right] at eq
  unfold w
  linarith

lemma w_from_A : f.w = (1 - a) * ⟪f.A - f.P, f.A - f.P⟫ := by
  rw [w, h.k_eq, real_inner_smul_right, mul_left_comm]
  exact congrArg ((1 - a) * ·) (chord f.outerP f.inside₁.mem_right)

lemma w_pos : 0 < f.w := by
  rw [h.w_from_A]
  exact mul_pos (sub_pos.mpr h.lt) (real_inner_self_pos.mpr (sub_ne_zero.mpr f.pa.symm))

lemma kk : ⟪f.k, f.k⟫ = (1 - a) * f.w := by
  rw [h.w_from_A, h.k_eq, real_inner_smul_left, real_inner_smul_right]

lemma ll : ⟪f.l, f.l⟫ = a * f.w := by
  have from_B : f.w = a * ⟪f.B - f.P, f.B - f.P⟫ := by
    rw [← h.wL, h.l_eq, real_inner_smul_right, mul_left_comm]
    exact congrArg (a * ·) (chord f.outerP f.inside₂.mem_right)
  rw [from_B, h.l_eq, real_inner_smul_left, real_inner_smul_right]

/-- The perpendicular bisector of AK determines the projection of Q onto PK. -/
lemma qk : 2 * ⟪f.q, f.k⟫ = (2 - a) * f.w := by
  have eq : 2 * ⟪f.q, f.A - f.P⟫ - 2 * ⟪f.q, f.k⟫ =
      ⟪f.A - f.P, f.A - f.P⟫ - ⟪f.k, f.k⟫ := bisector f.P f.qa
  rw [h.k_eq, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right] at eq
  rw [h.w_from_A, h.k_eq, real_inner_smul_right]
  apply mul_left_cancel₀ h.pos.ne'
  linear_combination (1 - a) * eq

lemma ql : 2 * ⟪f.q, f.l⟫ = (1 + a) * f.w := by
  have eq : 2 * ⟪f.q, f.l⟫ - 2 * ⟪f.q, f.k⟫ = ⟪f.l, f.l⟫ - ⟪f.k, f.k⟫ := bisector f.P f.ql
  linear_combination eq + h.qk + h.ll - h.kk

/-! ### A vector along the common chord PS -/

lemma along_chord : ∃ t : ℝ, t • f.s = f.W a := by
  have zk : 2 * ⟪f.z, f.k⟫ = (1 - a) * f.w := (chord f.gammaP f.gammaK).trans h.kk
  have zl : 2 * ⟪f.z, f.l⟫ = a * f.w := (chord f.gammaP f.gammaL).trans h.ll
  have ok := f.wK
  have nonzero : f.o - f.z ≠ 0 := by
    intro eq
    have pos := mul_pos h.pos h.w_pos
    rw [sub_eq_zero.mp eq] at ok
    exact pos.ne' (by linear_combination zk - ok)
  have perp : ⟪f.o - f.z, f.W a⟫ = 0 := by
    apply mul_left_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0)
    simp only [W, inner_sub_left, inner_sub_right, real_inner_smul_right]
    linear_combination (1 - a) * (ok - zk) - a * (h.wL - zl)
  have chord_perp : ⟪f.o - f.z, f.s⟫ = 0 := by
    rw [inner_sub_left, sub_eq_zero]
    exact mul_left_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0)
      ((chord f.outerP f.outerS).trans (chord f.gammaP f.gammaS).symm)
  exact Submodule.mem_span_singleton.mp
    (Submodule.mem_span_singleton_of_inner_eq_zero_of_inner_eq_zero
      nonzero (sub_ne_zero.mpr f.sp) perp chord_perp)

lemma project_S : 2 * ⟪f.s, f.W a⟫ = 2 * (1 - 2 * a) * f.w := by
  have eq : ⟪f.s, f.W a⟫ = 2 * ⟪f.o, f.W a⟫ := by
    obtain ⟨t, e⟩ := h.along_chord
    rw [← e, real_inner_smul_right, real_inner_smul_right, mul_left_comm 2 t]
    exact congrArg (t * ·) (chord f.outerP f.outerS).symm
  rw [eq, W, inner_sub_right, real_inner_smul_right, real_inner_smul_right]
  linear_combination 2 * (1 - a) * f.wK - 2 * a * h.wL

lemma project_Q : 2 * ⟪f.q, f.W a⟫ = 2 * (1 - 2 * a) * f.w := by
  rw [W, inner_sub_right, real_inner_smul_right, real_inner_smul_right]
  linear_combination (1 - a) * h.qk - a * h.ql

lemma project_R : 2 * ⟪f.R - f.P, f.W a⟫ = 2 * (1 - 2 * a) * f.w := by
  obtain ⟨t, eq⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp f.onSQ
  rw [← eq, project_line]
  change (1 - t) * (2 * ⟪f.s, f.W a⟫) + t * (2 * ⟪f.q, f.W a⟫) = _
  rw [h.project_S, h.project_Q]
  ring

/-! ### Locate R on the line of centers -/

lemma project₁ : 2 * ⟪f.ω₁.center - f.P, f.W a⟫ =
    2 * (1 - 2 * a) * f.w + a * ⟪f.d, f.d⟫ := by
  rw [h.center₁]
  simp only [W, d, inner_add_left, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm f.k f.l, h.kk, h.ll]
  linear_combination a * (1 - a) * f.wK - a ^ 2 * h.wL

lemma project₂ : 2 * ⟪f.ω₂.center - f.P, f.W a⟫ =
    2 * (1 - 2 * a) * f.w - (1 - a) * ⟪f.d, f.d⟫ := by
  rw [h.center₂]
  simp only [W, d, inner_add_left, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm f.k f.l, h.kk, h.ll]
  linear_combination (1 - a) ^ 2 * f.wK - a * (1 - a) * h.wL

lemma centers_ne : f.ω₁.center ≠ f.ω₂.center := by
  intro eq
  have first := h.project₁
  rw [eq] at first
  exact (real_inner_self_pos.mpr f.d_ne).ne' (by linear_combination h.project₂ - first)

lemma divide_R : f.R = AffineMap.lineMap f.ω₁.center f.ω₂.center a := by
  obtain ⟨t, eq⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp f.onCenters
  have proj := h.project_R
  rw [← eq, project_line, h.project₁, h.project₂] at proj
  have ta : t = a := by
    apply mul_right_cancel₀ (real_inner_self_pos.mpr f.d_ne).ne'
    linear_combination -proj
  rwa [ta, eq_comm] at eq

end Division

end Figure

/-- X and R divide the two segments internally at the same fraction of their lengths. -/
public theorem same_division (f : Figure) :
    ∃ a ∈ Set.Ioo (0 : ℝ) 1, f.ω₁.center ≠ f.ω₂.center ∧
      f.X = AffineMap.lineMap f.A f.B a ∧ f.R = AffineMap.lineMap f.ω₁.center f.ω₂.center a := by
  obtain ⟨a, h⟩ := f.division
  exact ⟨a, ⟨h.pos, h.lt⟩, h.centers_ne, h.divide, h.divide_R⟩

public theorem solution (f : Figure) :
    dist f.ω₁.center f.R / dist f.R f.ω₂.center = dist f.A f.X / dist f.X f.B := by
  obtain ⟨a, _, ne, hx, hr⟩ := same_division f
  rw [hx, hr, dist_left_lineMap, dist_lineMap_right, dist_left_lineMap, dist_lineMap_right,
    mul_div_mul_right _ _ (dist_ne_zero.mpr ne), mul_div_mul_right _ _ (dist_ne_zero.mpr f.ab)]

end

end Bariz.Turkey.TST2025.P7
