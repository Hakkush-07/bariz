module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Sphere.Tangent

import Mathlib.Geometry.Euclidean.Inversion.Basic
import Mathlib.Geometry.Euclidean.Sphere.Power
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Problem for a Lecture on Inversion, 2021

Proposed by Hakan Karakuş.
[Problem on AoPS](https://artofproblemsolving.com/community/u439600h2702342p23548906) ·
[Author's solution](https://hakan-karakus.com/problems#2021-inversion-lecture-problem)

Let $A,B,C,D$ lie on a circle $\omega$ in that order, with $AC$ and $BD$ meeting at $E$.
A circle $\sigma$ is tangent to segments $AE,BE$ at $P,Q$, respectively, and internally
tangent to $\omega$ at $X$. The circumcircles of $PQC$ and $PQD$ meet $\omega$ again
at $K$ and $L$, respectively. Prove that $AB$, $KL$ and the tangent to $\omega$ at $X$
are concurrent.

The original solution takes $M$ to be the intersection of $AB$ and the tangent.
A finite $M$ exists exactly when $AX\ne BX$. If $AX=BX$, all three lines are parallel.
We prove both cases and give an example of the exception below.

## Solution

Invert with center $X$ and radius $1$. Take $X$ as the origin and its tangent to
$\omega$ as the horizontal axis. Write $a,b,\ldots$ for the horizontal coordinates of
$A',B',\ldots$ after inversion.

The circles $\omega$ and $\sigma$ become parallel horizontal lines. The circles
$(PQC)$ and $(PQD)$ invert to circles, so $P'Q'C'K'$ and $P'Q'D'L'$ are isosceles
trapezoids. The midpoints of two parallel chords lie on a common perpendicular
diameter, hence
$$
p+q=c+k=d+l.
$$
The line $AC$ inverts to a circle through $X,A',C'$ tangent to the horizontal line
$P'Q'$ at $P'$. Its center lies directly above or below $P'$, so $a+c=2p$.
Similarly $b+d=2q$. Adding gives
$$
k+l=2p+2q-c-d=a+b.
$$

The inverse of $AB$ is the circle through $X,A',B'$. Its center has horizontal
coordinate $(a+b)/2$, so its second intersection with the horizontal axis has
coordinate $m=a+b$. Since $m=k+l$, the same point lies on the inverse of $KL$.
When $m\ne0$, invert this point back to obtain $M$ on all three lines.

If $m=0$, the two images $A',B'$ are symmetric about the vertical axis.
Equivalently $AX=BX$, and $AB$ is parallel to the tangent. The same holds for $KL$.

## The parallel case occurs

Take $A=(-3,4)$, $B=(3,4)$, $C=(3,-4)$ and $D=(-3,-4)$. The small circle has
center $(0,25/8)$ and radius $15/8$. It touches the diagonals at their respective
halfway points from $A,B$ to $E$ and touches $\omega$ at $X=(0,5)$.
Here $P,Q,C,D$ are concyclic, so $K=D$ and $L=C$. The three lines have equations
$y=4$, $y=-4$ and $y=5$.
-/

open EuclideanGeometry
open scoped Affine EuclideanSpace RealInnerProductSpace

namespace Bariz.Lectures.Inversion2021

public abbrev Point := EuclideanSpace ℝ (Fin 2)

variable {ω σ τ : Sphere Point} {A B C D E P Q X K L M U V u : Point}

/-- Position vector of the inverse of Y under unit inversion about X. -/
noncomputable def invVec (X Y : Point) : Point := inversion X 1 Y - X

noncomputable def weight (X Y : Point) : ℝ := (dist Y X ^ 2)⁻¹

/-- The x-coordinate after inversion. We can use any nonzero horizontal
vector u, since scaling every coordinate by the same factor is harmless. -/
noncomputable def abscissa (X u Y : Point) : ℝ := ⟪u, invVec X Y⟫

lemma invVec_eq (X Y : Point) : invVec X Y = weight X Y • (Y - X) := by
  simpa [invVec, weight, vsub_eq_sub, one_div] using inversion_vsub_center X 1 Y

lemma invVec_injective (X : Point) : Function.Injective (invVec X) :=
  fun _ _ h => inversion_injective X one_ne_zero (sub_left_injective h)

lemma invVec_sq (X Y : Point) : ⟪invVec X Y, invVec X Y⟫ = weight X Y := by
  rw [real_inner_self_eq_norm_sq, invVec, ← dist_eq_norm, dist_inversion_center]
  simp [weight, one_div]

lemma weight_pos (h : U ≠ X) : 0 < weight X U := by
  have := dist_pos.mpr h
  unfold weight
  positivity

/-- Two distinct images on a horizontal line. -/
structure Horizontal (X u U V : Point) : Prop where
  left : U ≠ X
  right : V ≠ X
  along : ∃ t : ℝ, t ≠ 0 ∧ invVec X U - invVec X V = t • u

lemma weight_difference {t : ℝ} (h : invVec X U - invVec X V = t • u) :
    weight X U - weight X V = t * (abscissa X u U + abscissa X u V) := by
  calc
    _ = ⟪invVec X U - invVec X V, invVec X U + invVec X V⟫ := by
      rw [inner_sub_left, inner_add_right, inner_add_right,
        real_inner_comm (invVec X U) (invVec X V), invVec_sq, invVec_sq]
      ring
    _ = _ := by rw [h, real_inner_smul_left, inner_add_right]; rfl

/-- On a circle whose equation after inversion is a|Y'|² + b = 2 N · Y',
the x-coordinates at the ends of a horizontal chord have constant sum. -/
lemma Horizontal.chord_sum (h : Horizontal X u U V) {a b : ℝ} {N : Point}
    (hu : a * weight X U + b = 2 * ⟪N, invVec X U⟫)
    (hv : a * weight X V + b = 2 * ⟪N, invVec X V⟫) :
    a * (abscissa X u U + abscissa X u V) = 2 * ⟪N, u⟫ := by
  obtain ⟨t, ht, along⟩ := h.along
  apply mul_left_cancel₀ ht
  rw [mul_left_comm, ← weight_difference along, mul_left_comm t, ← real_inner_smul_right,
    ← along, inner_sub_right]
  linarith only [hu, hv]

lemma circle_image (h : U ∈ τ) (ne : U ≠ X) :
    τ.power X * weight X U + 1 = 2 * ⟪τ.center - X, invVec X U⟫ := by
  have hsq : ‖(τ.center - X) - (U - X)‖ ^ 2 = τ.radius ^ 2 := by
    rw [sub_sub_sub_cancel_right, ← dist_eq_norm, dist_comm, mem_sphere.mp h]
  rw [norm_sub_sq_real, ← dist_eq_norm, dist_comm τ.center, ← dist_eq_norm] at hsq
  have hd := dist_ne_zero.mpr ne
  rw [invVec_eq, real_inner_smul_right, Sphere.power, weight]
  field_simp
  linarith only [hsq]

/-- Parallel chords of the same inverted circle give equal sums. -/
lemma trapezoid (hpq : Horizontal X u P Q) (hck : Horizontal X u C K)
    (hp : P ∈ τ) (hq : Q ∈ τ) (hc : C ∈ τ) (hk : K ∈ τ) (hx : X ∉ τ) :
    abscissa X u P + abscissa X u Q = abscissa X u C + abscissa X u K := by
  have hr : 0 ≤ τ.radius := (mem_sphere.mp hp) ▸ dist_nonneg
  apply mul_left_cancel₀ (mt (Sphere.power_eq_zero_iff_mem_sphere hr).mp hx)
  rw [hpq.chord_sum (circle_image hp hpq.left) (circle_image hq hpq.right),
    hck.chord_sum (circle_image hc hck.left) (circle_image hk hck.right)]

/-- A circle through X becomes a line with normal vector O − X. -/
lemma through_center (hx : X ∈ ω) (hy : U ∈ ω) (ne : U ≠ X) :
    2 * ⟪ω.center - X, invVec X U⟫ = 1 := by
  have h := circle_image hy ne
  rw [Sphere.power, mem_sphere.mp hx, sub_self, zero_mul, zero_add] at h
  exact h.symm

lemma image_direction (hx : X ∈ ω) (ha : A ∈ ω) (hb : B ∈ ω) (ax : A ≠ X) (bx : B ≠ X) :
    ⟪ω.center - X, invVec X A - invVec X B⟫ = 0 := by
  rw [inner_sub_right]
  linarith only [through_center hx ha ax, through_center hx hb bx]

lemma horizontal_chord (hx : X ∈ ω) (hu : u ≠ 0) (perp : ⟪ω.center - X, u⟫ = 0)
    (ha : A ∈ ω) (hb : B ∈ ω) (ax : A ≠ X) (bx : B ≠ X) (ab : A ≠ B) :
    Horizontal X u A B := by
  have normal : ω.center - X ≠ 0 := by
    intro h
    have bad := through_center hx ha ax
    rw [h, inner_zero_left, mul_zero] at bad
    exact zero_ne_one bad
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp
    (Submodule.mem_span_singleton_of_inner_eq_zero_of_inner_eq_zero normal hu
      (image_direction hx ha hb ax bx) perp)
  refine ⟨ax, bx, t, ?_, ht.symm⟩
  intro h
  rw [h, zero_smul] at ht
  exact ab (invVec_injective X (sub_eq_zero.mp ht.symm))

/-- Inverting the tangent to σ at P gives a circle through the origin.
Its equation follows by taking the dot product with the radius at P. -/
lemma tangent_image (hx : X ∈ σ) (hp : P ∈ σ) (h : U ∈ σ.orthRadius P) :
    dist P X ^ 2 * weight X U + 0 = 2 * ⟪P - σ.center, invVec X U⟫ := by
  have perp : ⟪P - σ.center, U - P⟫ = 0 := Sphere.mem_orthRadius_iff_inner_right.mp h
  have chord : ⟪P - σ.center, P - X⟫ = dist P X ^ 2 / 2 := by
    have eq := AffineSubspace.mem_perpBisector_iff_inner_eq.mp
      (AffineSubspace.mem_perpBisector_iff_dist_eq.mpr
        (dist_center_eq_dist_center_of_mem_sphere' hp hx))
    rw [vsub_eq_sub, vsub_eq_sub, ← neg_sub P σ.center, ← neg_sub P X,
      inner_neg_left, inner_neg_right, neg_neg] at eq
    exact eq
  rw [invVec_eq, real_inner_smul_right, ← sub_add_sub_cancel U P X, inner_add_right, perp, chord]
  ring

/-- The inverted circle is tangent to the horizontal line P'Q' at P'.
Thus the midpoint of its chord A'C' has x-coordinate p. -/
lemma tangent_sum (hac : Horizontal X u A C) (hx : X ∈ σ) (px : P ≠ X)
    (hp : σ.IsTangentAt P (line[ℝ, A, C])) (perp : ⟪σ.center - X, u⟫ = 0) :
    abscissa X u A + abscissa X u C = 2 * abscissa X u P := by
  have left := tangent_image hx hp.mem_sphere (hp.le_orthRadius (left_mem_affineSpan_pair ℝ A C))
  have right := tangent_image hx hp.mem_sphere (hp.le_orthRadius (right_mem_affineSpan_pair ℝ A C))
  have h := pow_ne_zero 2 (dist_ne_zero.mpr px)
  apply mul_left_cancel₀ h
  rw [hac.chord_sum left right, ← sub_sub_sub_cancel_right P σ.center X,
    inner_sub_left, perp, sub_zero, real_inner_comm u, abscissa, invVec_eq, real_inner_smul_right,
    weight, mul_left_comm (dist P X ^ 2), ← mul_assoc (dist P X ^ 2), mul_inv_cancel₀ h, one_mul]

/-- Internally tangent circles through X have parallel images. -/
lemma same_direction (h : σ.IsIntTangentAt ω X) (hp : P ∈ σ) (px : P ≠ X)
    (perp : ⟪σ.center - X, u⟫ = 0) : ⟪ω.center - X, u⟫ = 0 := by
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp h.wbtw.symm.mem_affineSpan
  rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] at ht
  have scale : σ.center - X = t • (ω.center - X) := by rw [← ht, add_sub_cancel_right]
  have ne : t ≠ 0 := by
    intro hzero
    have bad := through_center h.mem_left hp px
    rw [scale, hzero, zero_smul, inner_zero_left, mul_zero] at bad
    exact zero_ne_one bad
  rw [scale, real_inner_smul_left] at perp
  exact (mul_eq_zero.mp perp).resolve_left ne

/-- Distinct points on ω other than X have distinct inverted x-coordinates. -/
lemma Horizontal.distinct (h : Horizontal X u U V) (hu : u ≠ 0) :
    abscissa X u U ≠ abscissa X u V := by
  obtain ⟨t, ht, along⟩ := h.along
  rw [abscissa, abscissa, ← sub_ne_zero, ← inner_sub_right, along, real_inner_smul_right]
  exact mul_ne_zero ht (mt inner_self_eq_zero.mp hu)

/-- The order on the outer circle is encoded by E lying strictly inside both
diagonals. The contact points are on the segments AE and BE. The circles Γ and Δ
are the circumcircles of PQC and PQD, respectively. -/
public structure Figure where
  ω : Sphere Point
  σ : Sphere Point
  Γ : Sphere Point
  Δ : Sphere Point
  A : Point
  B : Point
  C : Point
  D : Point
  E : Point
  P : Point
  Q : Point
  X : Point
  K : Point
  L : Point
  a : A ∈ ω
  b : B ∈ ω
  c : C ∈ ω
  d : D ∈ ω
  ab : A ≠ B
  cd : C ≠ D
  ac : Sbtw ℝ A E C
  bd : Sbtw ℝ B E D
  ap : Wbtw ℝ A P E
  bq : Wbtw ℝ B Q E
  pq : P ≠ Q
  tangentP : σ.IsTangentAt P (line[ℝ, A, C])
  tangentQ : σ.IsTangentAt Q (line[ℝ, B, D])
  tangentX : σ.IsIntTangentAt ω X
  first : P ∈ Γ ∧ Q ∈ Γ ∧ C ∈ Γ ∧ K ∈ Γ
  second : P ∈ Δ ∧ Q ∈ Δ ∧ D ∈ Δ ∧ L ∈ Δ
  k : K ∈ ω
  l : L ∈ ω
  ck : C ≠ K
  dl : D ≠ L

/-- The contact point P of the small circle with AC cannot lie on ω.
Otherwise AC would be tangent to ω at P as well, forcing A = P = C. -/
lemma contact_points (ha : A ∈ ω) (hc : C ∈ ω) (ac : A ≠ C)
    (hp : σ.IsTangentAt P (line[ℝ, A, C])) (hx : σ.IsIntTangentAt ω X)
    (hq : Q ∈ σ) (qp : Q ≠ P) :
    P ≠ X ∧ A ≠ X ∧ C ≠ X ∧ C ∉ σ := by
  have off : P ∉ ω := by
    intro h
    have common : σ.IsIntTangentAt ω P := by
      refine ⟨hp.mem_sphere, h, ?_⟩
      rw [← dist_add_dist_eq_iff, mem_sphere'.mp hp.mem_sphere, mem_sphere'.mp h,
        dist_comm ω.center, hx.isIntTangent.dist_center, sub_add_cancel]
    have tangent : ω.IsTangentAt P (line[ℝ, A, C]) := by
      refine ⟨h, hp.mem_space, fun Y hy => ?_⟩
      rw [Sphere.mem_orthRadius_iff_inner_right, ← neg_vsub_eq_vsub_rev, inner_neg_left,
        neg_eq_zero]
      apply same_direction common hq qp
      rw [← neg_sub, inner_neg_left, neg_eq_zero]
      exact hp.inner_right_eq_zero_of_mem hy
    exact ac ((tangent.eq_of_mem_of_mem ha (left_mem_affineSpan_pair _ _ _)).trans
      (tangent.eq_of_mem_of_mem hc (right_mem_affineSpan_pair _ _ _)).symm)
  have notA : A ∉ σ := fun hh =>
    off ((hp.eq_of_mem_of_mem hh (left_mem_affineSpan_pair ℝ A C)) ▸ ha)
  have notC : C ∉ σ := fun hh =>
    off ((hp.eq_of_mem_of_mem hh (right_mem_affineSpan_pair ℝ A C)) ▸ hc)
  exact ⟨fun e => off (e.symm ▸ hx.mem_right), fun e => notA (e.symm ▸ hx.mem_left),
    fun e => notC (e.symm ▸ hx.mem_left), notC⟩

/-- If (PQC) contained X, it would coincide with σ at three distinct points. -/
lemma avoids_center (hp : P ∈ σ) (hq : Q ∈ σ) (hx : X ∈ σ)
    (pq : P ≠ Q) (px : P ≠ X) (qx : Q ≠ X) (hc : C ∉ σ)
    (h : P ∈ τ ∧ Q ∈ τ ∧ C ∈ τ ∧ K ∈ τ) : X ∉ τ := by
  intro bad
  have ne : σ ≠ τ := fun e => hc (e.symm ▸ h.2.2.1)
  exact (eq_of_mem_sphere_of_mem_sphere_of_finrank_eq_two (by simp [Point]) ne pq
    hp hq hx h.1 h.2.1 bad).elim px.symm qx.symm

/-- Use P'Q' as the horizontal direction. The two trapezoids and the two
tangencies give exactly the four sums used in the inversion proof. -/
lemma inverted_chords (f : Figure) :
    ∃ u : Point, u ≠ 0 ∧ ⟪f.ω.center - f.X, u⟫ = 0 ∧
      Horizontal f.X u f.A f.B ∧ Horizontal f.X u f.K f.L ∧
      abscissa f.X u f.A + abscissa f.X u f.B = abscissa f.X u f.K + abscissa f.X u f.L := by
  have hp := f.tangentP.mem_sphere
  have hq := f.tangentQ.mem_sphere
  have hx := f.tangentX.mem_left
  have ⟨px, ax, cx, hc⟩ :=
    contact_points f.a f.c f.ac.left_ne_right f.tangentP f.tangentX hq f.pq.symm
  have ⟨qx, bx, dx, hd⟩ :=
    contact_points f.b f.d f.bd.left_ne_right f.tangentQ f.tangentX hp f.pq
  have xΓ := avoids_center hp hq hx f.pq px qx hc f.first
  have xΔ := avoids_center hp hq hx f.pq px qx hd f.second
  have kx : f.K ≠ f.X := fun e => xΓ (e ▸ f.first.2.2.2)
  have lx : f.L ≠ f.X := fun e => xΔ (e ▸ f.second.2.2.2)
  let u := invVec f.X f.P - invVec f.X f.Q
  have hu : u ≠ 0 := sub_ne_zero.mpr ((invVec_injective f.X).ne f.pq)
  have small := image_direction hx hp hq px qx
  have outer := same_direction f.tangentX hp px small
  have chord {U V : Point} := horizontal_chord (A := U) (B := V) f.tangentX.mem_right hu outer
  have pq : Horizontal f.X u f.P f.Q := ⟨px, qx, 1, one_ne_zero, (one_smul ℝ u).symm⟩
  have ck := chord f.c f.k cx kx f.ck
  have dl := chord f.d f.l dx lx f.dl
  have ac := chord f.a f.c ax cx f.ac.left_ne_right
  have bd := chord f.b f.d bx dx f.bd.left_ne_right
  have sumCK := trapezoid pq ck f.first.1 f.first.2.1 f.first.2.2.1 f.first.2.2.2 xΓ
  have sumDL := trapezoid pq dl f.second.1 f.second.2.1 f.second.2.2.1 f.second.2.2.2 xΔ
  have sumAC := tangent_sum ac hx px f.tangentP small
  have sumBD := tangent_sum bd hx qx f.tangentQ small
  have kl : f.K ≠ f.L := by
    intro h
    have cd := chord f.c f.d cx dx f.cd
    rw [h] at sumCK
    exact cd.distinct hu (add_right_cancel (sumCK.symm.trans sumDL))
  refine ⟨u, hu, outer, chord f.a f.b ax bx f.ab,
    chord f.k f.l kx lx kl, ?_⟩
  linarith only [sumCK, sumDL, sumAC, sumBD]

/-- The sum a + b vanishes exactly when AX = BX. -/
lemma Horizontal.sum_zero_iff (h : Horizontal X u A B) :
    abscissa X u A + abscissa X u B = 0 ↔ dist A X = dist B X := by
  obtain ⟨t, ht, along⟩ := h.along
  conv_rhs =>
    rw [← pow_left_inj₀ dist_nonneg dist_nonneg (show (2 : ℕ) ≠ 0 by decide), ← inv_inj,
      ← sub_eq_zero]
  change _ ↔ weight X A - weight X B = 0
  rw [weight_difference along, mul_eq_zero, or_iff_right ht]

/-- On the tangent, m is the inverted x-coordinate of X + u/m. -/
lemma tangent_coordinate {m : ℝ} (hu : u ≠ 0) (hm : m ≠ 0) (X : Point) :
    abscissa X u (X + m⁻¹ • u) = m := by
  have ne : m⁻¹ • u ≠ 0 := smul_ne_zero (inv_ne_zero hm) hu
  rw [abscissa, invVec_eq, weight, dist_eq_norm, add_sub_cancel_left,
    ← real_inner_self_eq_norm_sq, real_inner_smul_right]
  have h : ⟪u, m⁻¹ • u⟫ = m * ⟪m⁻¹ • u, m⁻¹ • u⟫ := by
    rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hm, one_mul]
  rw [h, mul_left_comm, inv_mul_cancel₀ (mt inner_self_eq_zero.mp ne), mul_one]

/-- If M' lies on the horizontal axis with coordinate a + b,
then its inverse M lies on AB. -/
lemma Horizontal.intersection (h : Horizontal X u A B)
    (hm : abscissa X u M ≠ 0) (axis : abscissa X u M • (M - X) = u)
    (hs : abscissa X u A + abscissa X u B = abscissa X u M) :
    M ∈ line[ℝ, A, B] := by
  obtain ⟨t, ht, along⟩ := h.along
  have diff : weight X A - weight X B = t * abscissa X u M := by rw [weight_difference along, hs]
  have ne : weight X A - weight X B ≠ 0 := diff.symm ▸ mul_ne_zero ht hm
  have chord : (weight X A - weight X B) • (M - X) =
      weight X A • (A - X) - weight X B • (B - X) := by
    rw [diff, mul_smul, axis, ← along, invVec_eq, invVec_eq]
  apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
  refine ⟨-weight X B / (weight X A - weight X B), ?_⟩
  rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, ← eq_sub_iff_add_eq,
    div_eq_inv_mul, mul_smul, inv_smul_eq_iff₀ ne, ← sub_add_sub_cancel M X A, smul_add, chord]
  module

/-- A chord with endpoints equidistant from X is parallel to the tangent at X. -/
lemma parallel_chord (hx : X ∈ ω) (ha : A ∈ ω) (hb : B ∈ ω)
    (ax : A ≠ X) (ab : A ≠ B) (eq : dist A X = dist B X) :
    line[ℝ, A, B] ∥ ω.orthRadius X := by
  have normal : X -ᵥ ω.center ≠ 0 := by
    rw [vsub_ne_zero]
    intro e
    have bad := through_center hx ha ax
    rw [← e, sub_self, inner_zero_left, mul_zero] at bad
    exact zero_ne_one bad
  have perp : ⟪X -ᵥ ω.center, A -ᵥ B⟫ = 0 :=
    inner_vsub_vsub_of_dist_eq_of_dist_eq (dist_center_eq_dist_center_of_mem_sphere hb ha) eq.symm
  apply AffineSubspace.parallel_iff_direction_eq_and_eq_bot_iff_eq_bot.mpr
  constructor
  · rw [direction_affineSpan, vectorSpan_pair, Sphere.direction_orthRadius]
    refine le_antisymm ((Submodule.span_singleton_le_iff_mem _ _).mpr
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr perp)) ?_
    intro v hv
    exact Submodule.mem_span_singleton_of_inner_eq_zero_of_inner_eq_zero normal
      (vsub_ne_zero.mpr ab) (Submodule.mem_orthogonal_singleton_iff_inner_right.mp hv) perp
  · have left : line[ℝ, A, B] ≠ ⊥ :=
      (AffineSubspace.nonempty_iff_ne_bot _).mp ⟨A, left_mem_affineSpan_pair _ _ _⟩
    have right : ω.orthRadius X ≠ ⊥ :=
      (AffineSubspace.nonempty_iff_ne_bot _).mp ⟨X, ω.self_mem_orthRadius X⟩
    simp [left, right]

/-- The exceptional case. AB and KL are both parallel to the tangent. -/
public theorem parallel_case (f : Figure) (h : dist f.A f.X = dist f.B f.X) :
    line[ℝ, f.A, f.B] ∥ f.ω.orthRadius f.X ∧ line[ℝ, f.K, f.L] ∥ f.ω.orthRadius f.X := by
  obtain ⟨u, hu, _, ab, kl, sums⟩ := inverted_chords f
  have eq := kl.sum_zero_iff.mp (sums.symm.trans (ab.sum_zero_iff.mpr h))
  have ne : f.K ≠ f.L := fun e => kl.distinct hu (congrArg (abscissa f.X u) e)
  exact ⟨parallel_chord f.tangentX.mem_right f.a f.b ab.left f.ab h,
    parallel_chord f.tangentX.mem_right f.k f.l kl.left ne eq⟩

/-- The three lines concur whenever AX ≠ BX. The affine subspace
ω.orthRadius X is the tangent to ω at X. -/
public theorem solution (f : Figure) (h : dist f.A f.X ≠ dist f.B f.X) :
    ∃ M ∈ f.ω.orthRadius f.X, M ∈ line[ℝ, f.A, f.B] ∧ M ∈ line[ℝ, f.K, f.L] := by
  obtain ⟨u, hu, perp, ab, kl, sums⟩ := inverted_chords f
  let m := abscissa f.X u f.A + abscissa f.X u f.B
  have hm : m ≠ 0 := mt ab.sum_zero_iff.mp h
  let M := f.X + m⁻¹ • u
  have tangent : M ∈ f.ω.orthRadius f.X := by
    rw [Sphere.mem_orthRadius_iff_inner_right, vsub_eq_sub, vsub_eq_sub, ← neg_sub, inner_neg_left]
    simp only [M, add_sub_cancel_left, real_inner_smul_right, perp, mul_zero, neg_zero]
  have coord : abscissa f.X u M = m := tangent_coordinate hu hm f.X
  have axis : abscissa f.X u M • (M - f.X) = u := by
    rw [coord, show M - f.X = m⁻¹ • u by simp [M], smul_inv_smul₀ hm]
  have ne : abscissa f.X u M ≠ 0 := coord.symm ▸ hm
  exact ⟨M, tangent, ab.intersection ne axis coord.symm,
    kl.intersection ne axis (sums.symm.trans coord.symm)⟩

/-- A finite point of concurrence exists exactly when AX ≠ BX. -/
public theorem concurrence_iff (f : Figure) :
    (∃ M ∈ f.ω.orthRadius f.X, M ∈ line[ℝ, f.A, f.B] ∧ M ∈ line[ℝ, f.K, f.L]) ↔
      dist f.A f.X ≠ dist f.B f.X := by
  refine ⟨?_, solution f⟩
  rintro ⟨M, ht, hab, _⟩ eq
  have same := (AffineSubspace.eq_iff_direction_eq_of_mem hab ht).mpr
    (parallel_case f eq).1.direction_eq
  have ha : f.A ∈ f.ω.orthRadius f.X := same ▸ left_mem_affineSpan_pair ℝ f.A f.B
  have tangent := Sphere.isTangentAt_orthRadius_iff_mem.mpr f.tangentX.mem_right
  have ax := tangent.eq_of_mem_of_mem f.a ha
  obtain ⟨_, _, _, ab, _⟩ := inverted_chords f
  exact ab.left ax

/-! ## A rectangle in the parallel case -/

lemma on_circle {a b x y r : ℝ} (hr : 0 ≤ r) (h : (a - x) ^ 2 + (b - y) ^ 2 = r ^ 2) :
    (!₂[a, b] : Point) ∈ (⟨!₂[x, y], r⟩ : Sphere Point) := by
  rw [mem_sphere, ← pow_left_inj₀ dist_nonneg hr (show (2 : ℕ) ≠ 0 by decide)]
  simpa [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq] using h

lemma at_midpoint {Y : Point} (ne : A ≠ B) (eq : midpoint ℝ A B = Y) : Sbtw ℝ A Y B :=
  eq ▸ sbtw_midpoint_of_ne ℝ ne

lemma tangent_at {T : Point} (ht : T ∈ σ) (h : Sbtw ℝ A T B)
    (ha : ⟪T - σ.center, A - T⟫ = 0) (hb : ⟪T - σ.center, B - T⟫ = 0) :
    σ.IsTangentAt T (line[ℝ, A, B]) :=
  ⟨ht, h.wbtw.mem_affineSpan, affineSpan_pair_le_of_mem_of_mem
    (Sphere.mem_orthRadius_iff_inner_right.mpr ha) (Sphere.mem_orthRadius_iff_inner_right.mpr hb)⟩

/-- A 6 by 8 rectangle with K = D and L = C. The two auxiliary circles coincide. -/
public theorem counterexample :
    ∃ f : Figure, ¬ ∃ M ∈ f.ω.orthRadius f.X, M ∈ line[ℝ, f.A, f.B] ∧ M ∈ line[ℝ, f.K, f.L] := by
  let A : Point := !₂[-3, 4]
  let B : Point := !₂[3, 4]
  let C : Point := !₂[3, -4]
  let D : Point := !₂[-3, -4]
  let E : Point := !₂[0, 0]
  let X : Point := !₂[0, 5]
  let P : Point := !₂[-3 / 2, 2]
  let Q : Point := !₂[3 / 2, 2]
  let ω : Sphere Point := ⟨E, 5⟩
  let σ : Sphere Point := ⟨!₂[0, 25 / 8], 15 / 8⟩
  let Γ : Sphere Point := ⟨!₂[0, -25 / 16], Real.sqrt (3825 / 256)⟩
  have ac : Sbtw ℝ A E C := by
    apply at_midpoint
    · intro h; have := congrArg (· 0) h; norm_num [A, C] at this
    · ext i; fin_cases i <;> norm_num [A, C, E, midpoint_eq_smul_add, invOf_eq_inv]
  have bd : Sbtw ℝ B E D := by
    apply at_midpoint
    · intro h; have := congrArg (· 0) h; norm_num [B, D] at this
    · ext i; fin_cases i <;> norm_num [B, D, E, midpoint_eq_smul_add, invOf_eq_inv]
  have ap : Sbtw ℝ A P E := by
    apply at_midpoint ac.left_ne
    ext i; fin_cases i <;> norm_num [A, P, E, midpoint_eq_smul_add, invOf_eq_inv]
  have bq : Sbtw ℝ B Q E := by
    apply at_midpoint bd.left_ne
    ext i; fin_cases i <;> norm_num [B, Q, E, midpoint_eq_smul_add, invOf_eq_inv]
  have cd : C ≠ D := by intro h; have := congrArg (· 0) h; norm_num [C, D] at this
  have hc : C ∈ ω := on_circle (by norm_num) (by norm_num)
  have hd : D ∈ ω := on_circle (by norm_num) (by norm_num)
  have aux : P ∈ Γ ∧ Q ∈ Γ ∧ C ∈ Γ ∧ D ∈ Γ := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> apply on_circle (Real.sqrt_nonneg _) <;>
      rw [Real.sq_sqrt (by norm_num)] <;> norm_num
  let f : Figure := {
    ω, σ, Γ, Δ := Γ, A, B, C, D, E, P, Q, X, K := D, L := C
    a := on_circle (by norm_num) (by norm_num)
    b := on_circle (by norm_num) (by norm_num)
    c := hc, d := hd, ac, bd, ap := ap.wbtw, bq := bq.wbtw
    ab := by intro h; have := congrArg (· 0) h; norm_num [A, B] at this
    cd := cd
    pq := by intro h; have := congrArg (· 0) h; norm_num [P, Q] at this
    tangentP := by
      refine tangent_at (on_circle (by norm_num) (by norm_num)) (ac.trans_left ap) ?_ ?_ <;>
        norm_num [A, C, P, σ, PiLp.inner_apply, Fin.sum_univ_two]
    tangentQ := by
      refine tangent_at (on_circle (by norm_num) (by norm_num)) (bd.trans_left bq) ?_ ?_ <;>
        norm_num [B, D, Q, σ, PiLp.inner_apply, Fin.sum_univ_two]
    tangentX := by
      refine ⟨on_circle (by norm_num) (by norm_num), on_circle (by norm_num) (by norm_num),
        5 / 8, by norm_num, ?_⟩
      ext i; fin_cases i <;> norm_num [ω, E, σ, X, AffineMap.lineMap_apply_module]
    first := aux
    second := ⟨aux.1, aux.2.1, aux.2.2.2, aux.2.2.1⟩
    k := hd, l := hc
    ck := cd, dl := cd.symm }
  refine ⟨f, ?_⟩
  rw [concurrence_iff, not_not]
  change dist A X = dist B X
  rw [← pow_left_inj₀ dist_nonneg dist_nonneg (show (2 : ℕ) ≠ 0 by decide)]
  norm_num [A, B, X, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq]

end Bariz.Lectures.Inversion2021
