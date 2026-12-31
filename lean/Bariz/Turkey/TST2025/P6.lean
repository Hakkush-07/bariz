module

public import Mathlib.Analysis.Convex.Side
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Sphere.Tangent

import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2025, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3529931p34307913)

## Restatement

Let $ABC$ be a scalene triangle with incenter $I$ and incircle $\omega$, touching
$BC,AC,AB$ at $D,E,F$, respectively. The line $EF$ meets the circumcircle $\Omega$
at $G,H$, with $E$ between $F$ and $G$. A circle $\Gamma$ through $G,H$ touches
$\omega$ at $M$, with $M,D$ on opposite sides of $EF$. Let $\Gamma$ meet $BC$
at $K,L$, and let $N$ be the second intersection of $\Omega$ and $(AKL)$.

Prove that $NM$ and $AI$ intersect on $\Omega$ if and only if $HB$ and $GC$
intersect on $\Gamma$.

## Solution

### Put the chord EF at x = 1

Use $A$ as origin and take the half-sum and half-difference of
$\overrightarrow{AE},\overrightarrow{AF}$ as basis vectors. They are orthogonal
since $AE=AF$. With $AE$ as unit length the squared norm has the form
$q(x,y)=(1-z)x^2+zy^2$, where $0<z<1$. Write
$$
E=(1,1),\quad F=(1,-1),\quad B=(b,-b),\quad C=(c,c),
\qquad u=\tfrac{b+c}{2}=a+1,\quad v=\tfrac{c-b}{2},\quad p=bc.
$$
Here $b,c>1$ and $v\ne0$. Equal tangents give $BC=b+c-2=2a$.
Squaring and using $p=u^2-v^2$ gives
$$
a^2-v^2=zp,\qquad (1-z)p=2a+1.
$$
The base line is $ux-vy=p$. The circle equations, obtained by substituting
their known points, are
$$
\omega:\ q=2x-1,\qquad \Omega:\ q=ux+vy,\qquad
\Gamma:\ q=ux+vy+(1+r)(x-1).
$$
Indeed the powers of $\Omega$ and $\Gamma$ agree on $x=1$.

### Determine M and N

Write the center of $\Gamma$ as $I+k(M-I)$. Comparing the linear coefficients
of $\omega,\Gamma$ and substituting $M$ in both equations gives
$$
a=-2kzx_M,\quad v=2kzy_M,\quad r=2k(x_M-1).
$$
Since $x_D>1$ and $M$ is on the other side of $EF$, we have $0<x_M<1$.
Thus $r>0$. Eliminating $k$ and using $q(M)=2x_M-1$ gives
$$
M=\frac{(a,-v)}{a+zr},\qquad r^2=p.
$$
The power difference of $\Gamma$ and $(AKL)$ is a multiple of $ux-vy-p$
since it vanishes at $K,L$. Evaluating at $A$ fixes this multiple. Evaluating
at $N$ now gives $vy_N=-wx_N$, where $w=p-u=a+zp>0$. Thus $x_N\ne0$ and
$$
((1-z)v^2+zw^2)x_N=(1-zp)v^2.
$$

### The first intersection

Since $aw-v^2=(a+1)zp>0$, the line $NM$ misses $A$. The other point of
$\Omega$ on $AI$ is $J=(u/(1-z),0)$. Collinearity with $J$ is equivalent to
$$
(u-(1-z)x_N)y_M=(u-(1-z)x_M)y_N.
$$
Substitute the formulas above and cancel nonzero factors to obtain
$$
P=(r^2-2)a-(1-zr^2)(r+1)=0.
$$

### The second intersection

Write $G=(1,g), H=(1,-h)$. The equation of $\Omega$ gives
$z(g-h)=v$ and $zgh=a+z$. Since $g>1$ and $b-1=z(g+1)(h-1)>0$, also $h>1$.
Set $m=z(g+1)$, $n=z(h+1)$, $s=z(g+h)$ and $B_0=z(g+1)(h+1)=a+2z+s$.
With $t=x-1$, the two lines $HB,GC$ have equations
$$
m(y+h)=(1-m)t,\qquad n(y-g)=(n-1)t.
$$
Eliminating $y$ gives $\delta t=sB_0$, where
$\delta=m+n-2mn=(1-2z)s+2z(1-a-2z)$.
On the other hand, the equation of $\Gamma$ is
$$
(1-z)t^2+z(y+h)(y-g)=(a+2z+r)t.
$$
Multiply the two line equations to eliminate $(y+h)(y-g)$. Since $sB_0>0$,
we can cancel $t$ at an intersection. Substituting $\delta t=sB_0$ and using
$s^2=(a+2z)^2-zr^2$ reduces the condition to
$$
2a^2=(1+r)\delta.
$$
Conversely this forces $\delta\ne0$, so $t$ and then $y$ exist, and the steps reverse.

### Check the sign after squaring

Put $R=r+1$, $T=1-2z$ and $F_0=2a(a+zR)-2zTR$. The second condition says
$F_0=TRs$. Using $(1-z)r^2=2a+1$ and the formula for $s^2$ gives
$$
F_0^2-(TRs)^2=P\bigl(F_0-z(1-z)P\bigr).
$$
The second factor is positive. Indeed it expands to
$$
[2(1-z)a^2-zR]+za[T+2(1-z)R]+2z^2R.
$$
We have $r<a+1$ and $zr^2<a^2$, so $(1-z)r>1$ and
$zRr^2<a^2R<2(2a+1)a^2$. Thus both brackets are positive.
It follows that $F_0=TRs$ implies $P=0$. Conversely if $P=0$, then $F_0>0$
and $r^2TR=ar(r+2)>0$. Both sides have the same sign, proving the equivalence.
$\square$
-/

open EuclideanGeometry
open scoped Affine RealInnerProductSpace EuclideanSpace

namespace Bariz.Turkey.TST2025.P6

public abbrev Point := EuclideanSpace ℝ (Fin 2)

noncomputable section

/-- The four circles are the incircle, the circumcircle, the circle through G and H,
and the circumcircle of AKL. Only AB ≠ AC is needed from the scalene hypothesis. -/
public structure Figure where
  A : Point
  B : Point
  C : Point
  D : Point
  E : Point
  F : Point
  G : Point
  H : Point
  K : Point
  L : Point
  M : Point
  N : Point
  ω : Sphere Point
  Ω : Sphere Point
  Γ : Sphere Point
  Δ : Sphere Point
  unequal : dist A B ≠ dist A C
  betweenD : Sbtw ℝ B D C
  betweenE : Sbtw ℝ A E C
  betweenF : Sbtw ℝ A F B
  atD : ω.IsTangentAt D line[ℝ, B, C]
  atE : ω.IsTangentAt E line[ℝ, A, C]
  atF : ω.IsTangentAt F line[ℝ, A, B]
  omegaA : A ∈ Ω
  omegaB : B ∈ Ω
  omegaC : C ∈ Ω
  omegaG : G ∈ Ω
  omegaH : H ∈ Ω
  order : Sbtw ℝ F E G
  chord : H ∈ line[ℝ, E, F]
  distinctGH : G ≠ H
  gammaG : G ∈ Γ
  gammaH : H ∈ Γ
  tangent : ω.IsExtTangentAt Γ M ∨ ω.IsIntTangentAt Γ M ∨ Γ.IsIntTangentAt ω M
  side : (line[ℝ, E, F]).SOppSide D M
  gammaK : K ∈ Γ
  gammaL : L ∈ Γ
  baseK : K ∈ line[ℝ, B, C]
  baseL : L ∈ line[ℝ, B, C]
  distinctKL : K ≠ L
  deltaA : A ∈ Δ
  deltaK : K ∈ Δ
  deltaL : L ∈ Δ
  deltaN : N ∈ Δ
  omegaN : N ∈ Ω
  second : N ≠ A

namespace Figure

variable (f : Figure)

/-! ### Orthogonal coordinates determined by the two equal tangents -/

def U := (2 : ℝ)⁻¹ • ((f.E - f.A) + (f.F - f.A))
def V := (2 : ℝ)⁻¹ • ((f.E - f.A) - (f.F - f.A))

lemma equal_tangents : dist f.A f.E = dist f.A f.F :=
  f.atE.dist_eq_of_mem_of_mem f.atF (left_mem_affineSpan_pair ..) (left_mem_affineSpan_pair ..)

lemma perp : ⟪f.U, f.V⟫ = 0 := by
  have e := congrArg (fun d : ℝ => d ^ 2) f.equal_tangents
  rw [dist_comm, dist_comm f.A, dist_eq_norm, dist_eq_norm] at e
  rw [U, V, real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_sub_right,
    inner_sub_right (f.F - f.A) (f.E - f.A) (f.F - f.A),
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    real_inner_comm (f.F - f.A) (f.E - f.A)]
  rw [show ‖f.E - f.A‖ ^ 2 = ‖f.F - f.A‖ ^ 2 from e]
  ring

lemma v_ne : f.V ≠ 0 := by
  have ne := sub_ne_zero.mpr f.order.ne_left
  rw [V, sub_sub_sub_cancel_right]
  exact smul_ne_zero (by norm_num) ne

lemma u_ne : f.U ≠ 0 := by
  intro h
  have e := f.atE.inner_left_eq_zero_of_mem (left_mem_affineSpan_pair ℝ f.A f.C)
  have g := f.atF.inner_left_eq_zero_of_mem (left_mem_affineSpan_pair ℝ f.A f.B)
  have neg : f.F - f.A = -(f.E - f.A) := by
    rw [U, smul_eq_zero] at h
    exact eq_neg_of_add_eq_zero_right (h.resolve_left (by norm_num))
  rw [vsub_eq_sub, vsub_eq_sub, ← neg_sub f.E, ← sub_sub_sub_cancel_right f.E f.ω.center f.A,
    inner_neg_left, inner_sub_right] at e
  rw [vsub_eq_sub, vsub_eq_sub, ← neg_sub f.F, ← sub_sub_sub_cancel_right f.F f.ω.center f.A, neg,
    inner_neg_left, inner_neg_left, inner_sub_right, inner_neg_right] at g
  have pos := real_inner_self_pos.mpr (sub_ne_zero.mpr f.betweenE.ne_left)
  linarith

lemma expand (P : Point) : ∃ x y : ℝ, x • f.U + y • f.V = P - f.A := by
  have lin : LinearIndependent ℝ ![f.U, f.V] := by
    rw [linearIndependent_fin2]
    refine ⟨f.v_ne, fun k hk => ?_⟩
    change k • f.V = f.U at hk
    have h := f.perp
    rw [← hk, real_inner_smul_left] at h
    have zero := (mul_eq_zero.mp h).resolve_right (real_inner_self_pos.mpr f.v_ne).ne'
    exact f.u_ne (by rw [← hk, zero, zero_smul])
  have span := lin.span_eq_top_of_card_eq_finrank (by simp [Point])
  rw [Matrix.range_cons_cons_empty] at span
  exact Submodule.mem_span_pair.mp (by rw [span]; exact Submodule.mem_top)

def x (P : Point) := (f.expand P).choose
def y (P : Point) := (f.expand P).choose_spec.choose

lemma at_point (P : Point) : f.x P • f.U + f.y P • f.V = P - f.A :=
  (f.expand P).choose_spec.choose_spec

lemma unique {P : Point} {s t : ℝ} (h : s • f.U + t • f.V = P - f.A) :
    f.x P = s ∧ f.y P = t := by
  rw [← f.at_point P] at h
  have xeq := congrArg (fun W => ⟪W, f.U⟫) h
  have yeq := congrArg (fun W => ⟪W, f.V⟫) h
  simp only [inner_add_left, real_inner_smul_left, real_inner_comm f.U f.V, f.perp,
    mul_zero, zero_add, add_zero] at xeq yeq
  exact ⟨mul_right_cancel₀ (real_inner_self_pos.mpr f.u_ne).ne' xeq.symm,
    mul_right_cancel₀ (real_inner_self_pos.mpr f.v_ne).ne' yeq.symm⟩

lemma same {P Q : Point} (hx : f.x P = f.x Q) (hy : f.y P = f.y Q) : P = Q := by
  suffices P - f.A = Q - f.A from sub_left_inj.mp this
  rw [← f.at_point P, ← f.at_point Q, hx, hy]

lemma origin : f.x f.A = 0 ∧ f.y f.A = 0 := f.unique (by simp)
lemma at_e : f.x f.E = 1 ∧ f.y f.E = 1 := f.unique (by unfold U V; module)
lemma at_f : f.x f.F = 1 ∧ f.y f.F = -1 := f.unique (by unfold U V; module)

lemma interpolate (P Q : Point) (t : ℝ) :
    f.x (AffineMap.lineMap P Q t) = (1 - t) * f.x P + t * f.x Q ∧
    f.y (AffineMap.lineMap P Q t) = (1 - t) * f.y P + t * f.y Q := by
  apply f.unique
  have eq : AffineMap.lineMap P Q t - f.A =
      (1 - t) • (P - f.A) + t • (Q - f.A) := by rw [AffineMap.lineMap_apply_module]; module
  rw [eq, ← f.at_point P, ← f.at_point Q]
  module

lemma line_eq {P Q R : Point} (h : R ∈ line[ℝ, P, Q]) :
    (f.x Q - f.x P) * (f.y R - f.y P) = (f.y Q - f.y P) * (f.x R - f.x P) := by
  obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp h
  rw [(f.interpolate P Q t).1, (f.interpolate P Q t).2]
  ring

lemma on_ef {P : Point} (h : P ∈ line[ℝ, f.E, f.F]) : f.x P = 1 := by
  have eq := f.line_eq h
  rw [f.at_e.1, f.at_e.2, f.at_f.1, f.at_f.2] at eq
  linarith

lemma realize (x y : ℝ) : ∃ P, f.x P = x ∧ f.y P = y :=
  ⟨x • f.U + y • f.V + f.A, f.unique (by simp)⟩

lemma join {P Q R : Point} (ne : P ≠ Q)
    (eq : (f.x Q - f.x P) * (f.y R - f.y P) = (f.y Q - f.y P) * (f.x R - f.x P)) :
    R ∈ line[ℝ, P, Q] := by
  apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
  by_cases hx : f.x Q = f.x P
  · have hy : f.y Q ≠ f.y P := fun h => ne (f.same hx h).symm
    have rx : f.x R = f.x P := by
      rw [hx, sub_self, zero_mul] at eq
      exact sub_eq_zero.mp ((mul_eq_zero.mp eq.symm).resolve_left (sub_ne_zero.mpr hy))
    refine ⟨(f.y R - f.y P) / (f.y Q - f.y P), f.same ?_ ?_⟩
    · rw [(f.interpolate _ _ _).1, rx, hx]
      ring
    · rw [(f.interpolate _ _ _).2]
      field_simp [sub_ne_zero.mpr hy]
      ring
  · refine ⟨(f.x R - f.x P) / (f.x Q - f.x P), f.same ?_ ?_⟩
    · rw [(f.interpolate _ _ _).1]
      field_simp [sub_ne_zero.mpr hx]
      ring
    · rw [(f.interpolate _ _ _).2]
      field_simp [sub_ne_zero.mpr hx]
      linear_combination -eq

def scale := ⟪f.U, f.U⟫ + ⟪f.V, f.V⟫
def z := ⟪f.V, f.V⟫ / f.scale

lemma scale_pos : 0 < f.scale :=
  add_pos (real_inner_self_pos.mpr f.u_ne) (real_inner_self_pos.mpr f.v_ne)

lemma z_pos : 0 < f.z := div_pos (real_inner_self_pos.mpr f.v_ne) f.scale_pos

lemma z_lt : f.z < 1 := by
  rw [z, div_lt_one f.scale_pos, scale]
  exact lt_add_of_pos_left _ (real_inner_self_pos.mpr f.u_ne)

def q (z x y : ℝ) := (1 - z) * x ^ 2 + z * y ^ 2

lemma metric (P Q : Point) :
    dist P Q ^ 2 = f.scale * q f.z (f.x P - f.x Q) (f.y P - f.y Q) := by
  have diff : P - Q = (f.x P - f.x Q) • f.U + (f.y P - f.y Q) • f.V := by
    rw [← sub_sub_sub_cancel_right P Q f.A, ← f.at_point P, ← f.at_point Q]
    module
  have vz : ⟪f.V, f.V⟫ = f.scale * f.z := (mul_div_cancel₀ _ f.scale_pos.ne').symm
  have uz : ⟪f.U, f.U⟫ = f.scale * (1 - f.z) := by
    linarith only [vz, show ⟪f.U, f.U⟫ + ⟪f.V, f.V⟫ = f.scale from rfl]
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, diff]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm f.U f.V, f.perp, uz, vz, q]
  ring

/-- The equation of a circle in this frame is q(x,y) − ax − by + c = 0. -/
def cx (σ : Sphere Point) := 2 * (1 - f.z) * f.x σ.center
def cy (σ : Sphere Point) := 2 * f.z * f.y σ.center
def const (σ : Sphere Point) := (dist f.A σ.center ^ 2 - σ.radius ^ 2) / f.scale

lemma circle {σ : Sphere Point} {P : Point} (radius : 0 ≤ σ.radius) :
    P ∈ σ ↔ q f.z (f.x P) (f.y P) = f.cx σ * f.x P + f.cy σ * f.y P - f.const σ := by
  change dist P σ.center = σ.radius ↔ _
  conv_rhs => rw [← mul_right_inj' f.scale_pos.ne', mul_sub f.scale]
  rw [← sq_eq_sq₀ dist_nonneg radius, cx, cy, const, mul_div_cancel₀ _ f.scale_pos.ne',
    f.metric, f.metric, f.origin.1, f.origin.2]
  unfold q
  constructor <;> intro h <;> linear_combination h

lemma on {σ : Sphere Point} {P : Point} (h : P ∈ σ) :
    q f.z (f.x P) (f.y P) = f.cx σ * f.x P + f.cy σ * f.y P - f.const σ :=
  (f.circle (Sphere.radius_nonneg_of_mem h)).mp h

/-- Along a ray from A the same factor multiplies both coordinates and distance. -/
lemma ray {P Q : Point} (h : Sbtw ℝ f.A P Q) (xp : f.x P = 1) :
    1 < f.x Q ∧ f.y Q = f.x Q * f.y P ∧ dist f.A Q = f.x Q * dist f.A P := by
  obtain ⟨t, ⟨ht, ht'⟩, e⟩ := h.mem_image_Ioo
  have xy := f.interpolate f.A Q t
  rw [e, f.origin.1, f.origin.2, xp, mul_zero, zero_add, zero_add] at xy
  have distEq : dist f.A P = t * dist f.A Q := by
    rw [← e, dist_comm, dist_comm f.A Q, dist_eq_norm, dist_eq_norm, AffineMap.lineMap_apply_module,
      show (1 - t) • f.A + t • Q - f.A = t • (Q - f.A) by module, norm_smul,
      Real.norm_eq_abs, abs_of_pos ht]
  refine ⟨?_, ?_, ?_⟩
  · exact lt_of_mul_lt_mul_left (by rw [mul_one, ← xy.1]; exact ht') ht.le
  · rw [xy.2, ← mul_assoc, mul_comm (f.x Q), ← xy.1, one_mul]
  · rw [distEq, ← mul_assoc, mul_comm (f.x Q), ← xy.1, one_mul]

def a := (f.x f.C + f.x f.B) / 2 - 1
def v := (f.x f.C - f.x f.B) / 2

lemma b : f.x f.B = f.a + 1 - f.v ∧ f.y f.B = -f.x f.B ∧ 1 < f.x f.B := by
  obtain ⟨lt, eq, _⟩ := f.ray f.betweenF f.at_f.1
  exact ⟨by unfold a v; ring, by rw [eq, f.at_f.2, mul_neg_one], lt⟩

lemma c : f.x f.C = f.a + 1 + f.v ∧ f.y f.C = f.x f.C ∧ 1 < f.x f.C := by
  obtain ⟨lt, eq, _⟩ := f.ray f.betweenE f.at_e.1
  exact ⟨by unfold a v; ring, by rw [eq, f.at_e.2, mul_one], lt⟩

lemma a_pos : 0 < f.a := by linarith [f.b.1, f.c.1, f.b.2.2, f.c.2.2]

lemma v_nonzero : f.v ≠ 0 := by
  intro h
  apply f.unequal
  rw [(f.ray f.betweenF f.at_f.1).2.2, (f.ray f.betweenE f.at_e.1).2.2,
    f.equal_tangents, f.b.1, f.c.1, h]
  ring

def p := f.x f.B * f.x f.C

lemma product : f.p = (f.a + 1) ^ 2 - f.v ^ 2 := by
  rw [p, f.b.1, f.c.1]
  ring

lemma length : dist f.B f.C = 2 * f.a * dist f.A f.E := by
  have hb := f.atD.dist_eq_of_mem_of_mem f.atF (left_mem_affineSpan_pair ℝ f.B f.C)
    (right_mem_affineSpan_pair ℝ f.A f.B)
  have hc := f.atD.dist_eq_of_mem_of_mem f.atE (right_mem_affineSpan_pair ℝ f.B f.C)
    (right_mem_affineSpan_pair ℝ f.A f.C)
  rw [← f.betweenD.wbtw.dist_add_dist, dist_comm f.D, hb, hc, dist_comm f.B, dist_comm f.C]
  have b := f.betweenF.wbtw.dist_add_dist
  have c := f.betweenE.wbtw.dist_add_dist
  rw [(f.ray f.betweenF f.at_f.1).2.2, ← f.equal_tangents, f.b.1] at b
  rw [(f.ray f.betweenE f.at_e.1).2.2, f.c.1] at c
  linear_combination b + c

lemma scale_eq : dist f.A f.E ^ 2 = f.scale := by
  rw [f.metric, f.origin.1, f.origin.2, f.at_e.1, f.at_e.2, q]
  ring

/-- Equal tangents at B and C give the relation between the shape and the metric. -/
lemma shape : f.a ^ 2 - f.v ^ 2 = f.z * f.p := by
  have len := f.metric f.B f.C
  rw [f.length, mul_pow, f.scale_eq, f.b.2.1, f.c.2.1, f.b.1, f.c.1, q, mul_comm _ f.scale] at len
  have eq := mul_left_cancel₀ f.scale_pos.ne' len
  rw [f.product]
  linear_combination eq / 4

lemma prod_eq : (1 - f.z) * f.p = 2 * f.a + 1 := by
  linear_combination f.product + f.shape

lemma base {P : Point} (h : P ∈ line[ℝ, f.B, f.C]) :
    (f.a + 1) * f.x P - f.v * f.y P = f.p := by
  have eq := f.line_eq h
  rw [f.b.2.1, f.c.2.1, f.b.1, f.c.1] at eq
  rw [f.product]
  linear_combination -eq / 2

lemma m_side : f.x f.M < 1 := by
  have hd : 1 < f.x f.D := by
    obtain ⟨t, ⟨lo, hi⟩, eq⟩ := f.betweenD.mem_image_Ioo
    rw [← eq, (f.interpolate _ _ _).1]
    nlinarith only [mul_pos (sub_pos.mpr hi) (sub_pos.mpr f.b.2.2),
      mul_pos lo (sub_pos.mpr f.c.2.2)]
  obtain ⟨P, hp, between⟩ := f.side.exists_sbtw
  obtain ⟨t, ⟨lo, hi⟩, eq⟩ := between.mem_image_Ioo
  have x := f.on_ef hp
  rw [← eq, (f.interpolate _ _ _).1] at x
  by_contra! ge
  nlinarith only [x, mul_pos (sub_pos.mpr hi) (sub_pos.mpr hd),
    mul_nonneg lo.le (sub_nonneg.mpr ge)]

/-! ### The circle equations -/

lemma incircle : f.cx f.ω = 2 ∧ f.cy f.ω = 0 ∧ f.const f.ω = 1 := by
  have power : f.const f.ω = 1 := by
    rw [const, f.atE.dist_sq_eq_of_mem (left_mem_affineSpan_pair ℝ f.A f.C), f.scale_eq,
      add_sub_cancel_left, div_self f.scale_pos.ne']
  have e := f.on f.atE.mem_sphere
  have g := f.on f.atF.mem_sphere
  rw [f.at_e.1, f.at_e.2, q, power] at e
  rw [f.at_f.1, f.at_f.2, q, power] at g
  exact ⟨by linarith, by linarith, power⟩

lemma axis {P : Point} (h : P ∈ line[ℝ, f.A, f.ω.center]) : f.y P = 0 := by
  have y : f.y f.ω.center = 0 :=
    (mul_eq_zero.mp f.incircle.2.1).resolve_left (mul_ne_zero two_ne_zero f.z_pos.ne')
  obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp h
  rw [(f.interpolate _ _ t).2, y, f.origin.2]
  ring

lemma through_a {σ : Sphere Point} (h : f.A ∈ σ) : f.const σ = 0 := by
  have eq := f.on h
  rw [f.origin.1, f.origin.2, q] at eq
  linarith

lemma circumcircle : f.cx f.Ω = f.a + 1 ∧ f.cy f.Ω = f.v := by
  have b := f.on f.omegaB
  have c := f.on f.omegaC
  rw [f.b.2.1, f.through_a f.omegaA, q] at b
  rw [f.c.2.1, f.through_a f.omegaA, q] at c
  have left : f.x f.B = f.cx f.Ω - f.cy f.Ω := by
    apply mul_left_cancel₀ (zero_lt_one.trans f.b.2.2).ne'
    linear_combination b
  have right : f.x f.C = f.cx f.Ω + f.cy f.Ω := by
    apply mul_left_cancel₀ (zero_lt_one.trans f.c.2.2).ne'
    linear_combination c
  constructor <;> linarith only [left, right, f.b.1, f.c.1]

lemma omega_iff (P : Point) :
    P ∈ f.Ω ↔ q f.z (f.x P) (f.y P) = (f.a + 1) * f.x P + f.v * f.y P := by
  rw [f.circle (Sphere.radius_nonneg_of_mem f.omegaA), f.circumcircle.1,
    f.circumcircle.2, f.through_a f.omegaA, sub_zero]

lemma g_coords : f.x f.G = 1 ∧ 1 < f.y f.G := by
  obtain ⟨t, ⟨lo, hi⟩, eq⟩ := f.order.mem_image_Ioo
  have xy := f.interpolate f.F f.G t
  rw [eq, f.at_e.1, f.at_e.2, f.at_f.1, f.at_f.2] at xy
  constructor
  · apply mul_left_cancel₀ lo.ne'
    linarith [xy.1]
  · exact lt_of_mul_lt_mul_left (by linarith [xy.2]) lo.le

lemma h_coords : f.x f.H = 1 := f.on_ef f.chord

def g := f.y f.G
def h := -f.y f.H
def r := f.const f.Γ - 1
def s := f.z * (f.g + f.h)

lemma diff : f.y f.G ≠ f.y f.H :=
  fun e => f.distinctGH (f.same (f.g_coords.1.trans f.h_coords.symm) e)

/-- The powers of Ω and Γ differ by a multiple of x − 1. -/
lemma gamma : f.cx f.Γ = f.a + 1 + (1 + f.r) ∧ f.cy f.Γ = f.v := by
  have gh (P : Point) (hp : P ∈ f.Ω) (ht : P ∈ f.Γ) (hx : f.x P = 1) :
      f.a + 1 + f.v * f.y P = f.cx f.Γ + f.cy f.Γ * f.y P - f.const f.Γ := by
    have eq := ((f.omega_iff P).mp hp).symm.trans (f.on ht)
    rwa [hx, mul_one, mul_one] at eq
  have left := gh f.G f.omegaG f.gammaG f.g_coords.1
  have right := gh f.H f.omegaH f.gammaH f.h_coords
  have cy : f.cy f.Γ = f.v := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr f.diff)
    linear_combination right - left
  rw [cy] at left
  exact ⟨by unfold r; linarith, cy⟩

lemma gamma_iff (P : Point) :
    P ∈ f.Γ ↔ q f.z (f.x P) (f.y P) =
      (f.a + 1) * f.x P + f.v * f.y P + (1 + f.r) * (f.x P - 1) := by
  rw [f.circle (Sphere.radius_nonneg_of_mem f.gammaG), f.gamma.1, f.gamma.2]
  unfold r
  ring_nf

lemma roots : f.z * (f.g - f.h) = f.v ∧ f.z * (f.g * f.h) = f.a + f.z := by
  have eqG := (f.omega_iff _).mp f.omegaG
  have eqH := (f.omega_iff _).mp f.omegaH
  rw [q, f.g_coords.1] at eqG
  rw [q, f.h_coords] at eqH
  unfold g h
  have sum : f.z * (f.y f.G - -f.y f.H) = f.v := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr f.diff)
    linear_combination eqG - eqH
  exact ⟨sum, by linear_combination eqG - f.y f.G * sum⟩

lemma factors :
    f.x f.B - 1 = f.z * (f.g + 1) * (f.h - 1) ∧
    f.x f.C - 1 = f.z * (f.h + 1) * (f.g - 1) := by
  constructor
  · linear_combination f.b.1 + f.roots.1 - f.roots.2
  · linear_combination f.c.1 - f.roots.1 - f.roots.2

lemma h_gt : 1 < f.h := by
  have gt : 0 < f.z * (f.g + 1) := mul_pos f.z_pos (by unfold g; linarith [f.g_coords.2])
  have pos := sub_pos.mpr f.b.2.2
  rw [f.factors.1] at pos
  exact sub_pos.mp (pos_of_mul_pos_right pos gt.le)

lemma s_pos : 0 < f.s := mul_pos f.z_pos
  (add_pos (zero_lt_one.trans f.g_coords.2) (zero_lt_one.trans f.h_gt))

lemma disc : f.s ^ 2 = (f.a + 2 * f.z) ^ 2 - f.z * f.p := by
  unfold s
  linear_combination (f.z * (f.g - f.h) + f.v) * f.roots.1 + 4 * f.z * f.roots.2 - f.shape

/-! ### The point of tangency selects a sign -/

lemma contact : f.M ∈ f.ω ∧ f.M ∈ f.Γ ∧ f.Γ.center ∈ line[ℝ, f.M, f.ω.center] := by
  have col : f.M ∈ f.ω ∧ f.M ∈ f.Γ ∧
      Collinear ℝ ({f.M, f.ω.center, f.Γ.center} : Set Point) := by
    rcases f.tangent with ext | int | int
    · refine ⟨ext.mem_left, ext.mem_right, ?_⟩
      rw [Set.insert_comm]
      exact ext.wbtw.collinear
    · exact ⟨int.mem_left, int.mem_right, int.wbtw.symm.collinear⟩
    · refine ⟨int.mem_right, int.mem_left, ?_⟩
      rw [Set.pair_comm]
      exact int.wbtw.symm.collinear
  obtain ⟨inc, aux, line⟩ := col
  have me : f.M ≠ f.E :=
    (ne_of_mem_of_not_mem (left_mem_affineSpan_pair ℝ f.E f.F) f.side.right_notMem).symm
  have ne := Sphere.ne_center_of_mem_of_mem_of_ne inc f.atE.mem_sphere me
  exact ⟨inc, aux, line.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) ne⟩

lemma at_m : q f.z (f.x f.M) (f.y f.M) = 2 * f.x f.M - 1 := by
  rw [f.on f.contact.1, f.incircle.1, f.incircle.2.1, f.incircle.2.2, zero_mul, add_zero]

lemma mx_pos : 0 < f.x f.M := by
  have nn : 0 ≤ q f.z (f.x f.M) (f.y f.M) :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr f.z_lt.le) (sq_nonneg _))
      (mul_nonneg f.z_pos.le (sq_nonneg _))
  rw [f.at_m] at nn
  linarith

/-- Write the center of Γ as I + k(M − I), and compare the linear
coefficients of the two circle equations. -/
lemma homothety : ∃ k : ℝ, f.a = -2 * k * f.z * f.x f.M ∧
    f.v = 2 * k * f.z * f.y f.M ∧ f.r = 2 * k * (f.x f.M - 1) := by
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp f.contact.2.2
  let k := 1 - t
  have coords := f.interpolate f.M f.ω.center t
  rw [ht] at coords
  have x : f.a + f.r = k * (2 * (1 - f.z) * f.x f.M - 2) := by
    have ec := f.gamma.1
    have ic := f.incircle.1
    unfold cx at ec ic
    unfold k
    linear_combination 2 * (1 - f.z) * coords.1 - ec + t * ic
  have y : f.v = 2 * k * f.z * f.y f.M := by
    have ec := f.gamma.2
    have ic := f.incircle.2.1
    unfold cy at ec ic
    unfold k
    linear_combination 2 * f.z * coords.2 - ec + t * ic
  have rEq : f.r = 2 * k * (f.x f.M - 1) := by
    have onG := (f.gamma_iff _).mp f.contact.2.1
    have onI := f.at_m
    unfold q at onG onI
    linear_combination onG + f.x f.M * x + f.y f.M * y + (2 * k - 1) * onI
  exact ⟨k, by linear_combination x - rEq, y, rEq⟩

lemma m_coords :
    f.a * f.y f.M = -f.v * f.x f.M ∧
    f.a * (1 - f.x f.M) = f.z * f.r * f.x f.M := by
  obtain ⟨k, a, v, r⟩ := f.homothety
  rw [a, v, r]
  constructor <;> ring

lemma r_pos : 0 < f.r := by
  have pos := mul_pos f.a_pos (sub_pos.mpr f.m_side)
  rw [f.m_coords.2] at pos
  exact pos_of_mul_pos_right (pos_of_mul_pos_left pos f.mx_pos.le) f.z_pos.le

lemma r_sq : f.r ^ 2 = f.p := by
  have inc := f.at_m
  unfold q at inc
  apply mul_right_cancel₀ (pow_ne_zero 2 (mul_pos f.z_pos f.mx_pos).ne')
  linear_combination f.a ^ 2 * inc -
    f.z * (f.a * f.y f.M - f.v * f.x f.M) * f.m_coords.1 +
    f.z * f.x f.M ^ 2 * f.shape -
    (f.a * (1 - f.x f.M) + f.z * f.r * f.x f.M) * f.m_coords.2

/-! ### Comparing the two tests -/

def test (a z r : ℝ) := (r ^ 2 - 2) * a - (1 - z * r ^ 2) * (r + 1)
def den (a z s : ℝ) := (1 - 2 * z) * s + 2 * z * (1 - a - 2 * z)
def factor (a z r : ℝ) :=
  2 * a * (a + z * (r + 1)) - 2 * z * (1 - 2 * z) * (r + 1)

/-- The difference of squares factors into the test for NM and a positive
factor. We substitute for a to check the polynomial identity. -/
lemma factorization {a z r s : ℝ}
    (prod : (1 - z) * r ^ 2 = 2 * a + 1) (disc : s ^ 2 = (a + 2 * z) ^ 2 - z * r ^ 2) :
    factor a z r ^ 2 - ((1 - 2 * z) * (r + 1) * s) ^ 2 =
      test a z r * (factor a z r - z * (1 - z) * test a z r) := by
  have ha : a = ((1 - z) * r ^ 2 - 1) / 2 := by linarith
  rw [mul_pow _ s, disc]
  unfold test factor
  rw [ha]
  ring

lemma factor_pos {a z r : ℝ} (ha : 0 < a) (hz : 0 < z) (hr : 0 < r)
    (prod : (1 - z) * r ^ 2 = 2 * a + 1) (small : z * r ^ 2 < a ^ 2) :
    0 < factor a z r - z * (1 - z) * test a z r := by
  have low : r < a + 1 := by nlinarith
  have mid : 1 < (1 - z) * r := by
    apply lt_of_mul_lt_mul_right _ hr.le
    nlinarith only [low, ha, prod]
  have first : z * (r + 1) < 2 * (1 - z) * a ^ 2 := by
    apply lt_of_mul_lt_mul_right _ (sq_nonneg r)
    have h : 0 < r + 1 := by linarith
    nlinarith only [mul_lt_mul_of_pos_right small h, mul_lt_mul_of_pos_right low (sq_pos_of_pos ha),
      congrArg (fun t => 2 * t * a ^ 2) prod, mul_pos ha (sq_pos_of_pos ha)]
  have last : 0 < 1 - 2 * z + 2 * (1 - z) * (r + 1) := by
    have lt : z < 1 := by
      by_contra! ge
      nlinarith only [ge, hr, mid]
    nlinarith only [mid, lt]
  have eq : factor a z r - z * (1 - z) * test a z r =
      (2 * (1 - z) * a ^ 2 - z * (r + 1)) +
        z * a * (1 - 2 * z + 2 * (1 - z) * (r + 1)) + 2 * z ^ 2 * (r + 1) := by
    unfold factor test
    linear_combination -z * (a + r * z + z) * prod
  rw [eq]
  exact add_pos (add_pos (sub_pos.mpr first) (mul_pos (mul_pos hz ha) last)) (by positivity)

lemma same_test :
    test f.a f.z f.r = 0 ↔ 2 * f.a ^ 2 = (1 + f.r) * den f.a f.z f.s := by
  have prod := f.prod_eq
  have disc := f.disc
  rw [← f.r_sq] at prod disc
  have small : f.z * f.r ^ 2 < f.a ^ 2 := by
    rw [f.r_sq, ← f.shape]
    exact sub_lt_self _ (sq_pos_of_ne_zero f.v_nonzero)
  have pos := factor_pos f.a_pos f.z_pos f.r_pos prod small
  have eq := factorization prod disc
  have iff : 2 * f.a ^ 2 = (1 + f.r) * den f.a f.z f.s ↔
      factor f.a f.z f.r = (1 - 2 * f.z) * (f.r + 1) * f.s := by
    unfold den factor
    constructor <;> intro h <;> linear_combination h
  rw [iff]
  constructor
  · intro zero
    rw [zero, mul_zero, sub_zero] at pos
    rw [zero, zero_mul, sub_eq_zero] at eq
    have t : 0 < 1 - 2 * f.z := by
      have rel : f.r ^ 2 * (1 - 2 * f.z) * (f.r + 1) = f.a * f.r * (f.r + 2) := by
        unfold test at zero
        linear_combination (f.r + 1) * prod - zero
      have := f.r_pos
      have := f.a_pos
      have h : 0 < f.r ^ 2 * (1 - 2 * f.z) * (f.r + 1) := by rw [rel]; positivity
      exact pos_of_mul_pos_right (pos_of_mul_pos_left h (by positivity)) (sq_nonneg _)
    have := f.s_pos
    have := f.r_pos
    exact (sq_eq_sq₀ pos.le (by positivity)).mp eq
  · intro h
    rw [h, sub_self] at eq
    exact (mul_eq_zero.mp eq.symm).resolve_right (by rw [← h]; exact pos.ne')

/-! ### The radical axes and the point N -/

/-- The radical axis of Γ and Δ is BC. Since Ω and Δ both pass through A,
subtracting once more gives the line AN. -/
lemma radical : f.v * f.y f.N = (f.a + 1 - f.p) * f.x f.N := by
  let b := f.cx f.Γ - f.cx f.Δ
  let c := f.cy f.Γ - f.cy f.Δ
  have line (X : Point) (g : X ∈ f.Γ) (d : X ∈ f.Δ) :
      b * f.x X + c * f.y X = 1 + f.r := by
    unfold b c r
    have hd := f.on d
    rw [f.through_a f.deltaA] at hd
    linear_combination hd - f.on g
  have baseEq (X : Point) (h : X ∈ line[ℝ, f.B, f.C]) (g : X ∈ f.Γ) (d : X ∈ f.Δ) :
      (f.v * b + (f.a + 1) * c) * f.x X = f.v * (1 + f.r) + c * f.p := by
    linear_combination f.v * line X g d + c * f.base h
  have diff : f.x f.K ≠ f.x f.L := by
    intro e
    apply f.distinctKL (f.same e _)
    apply mul_left_cancel₀ f.v_nonzero
    have one := f.base f.baseK
    rw [e] at one
    linarith only [one, f.base f.baseL]
  have K := baseEq f.K f.baseK f.gammaK f.deltaK
  have L := baseEq f.L f.baseL f.gammaL f.deltaL
  have slope : f.v * b + (f.a + 1) * c = 0 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr diff)
    linear_combination K - L
  rw [slope, zero_mul] at K
  have ne : c ≠ 0 := by
    intro e
    rw [e, zero_mul, add_zero] at K
    exact mul_ne_zero f.v_nonzero (by linarith [f.r_pos] : 1 + f.r ≠ 0) K.symm
  have N : b * f.x f.N + c * f.y f.N = (1 + f.r) * f.x f.N := by
    have d := f.on f.deltaN
    rw [f.through_a f.deltaA] at d
    unfold b c
    rw [f.gamma.1, f.gamma.2]
    linear_combination d - (f.omega_iff _).mp f.omegaN
  apply mul_left_cancel₀ ne
  linear_combination f.v * N - f.x f.N * slope - f.x f.N * K

lemma nx_ne : f.x f.N ≠ 0 := by
  intro hx
  have hy := f.radical
  rw [hx, mul_zero] at hy
  exact f.second (f.same (hx.trans f.origin.1.symm)
    (((mul_eq_zero.mp hy).resolve_left f.v_nonzero).trans f.origin.2.symm))

def w := f.p - (f.a + 1)

lemma w_eq : f.w = f.a + f.z * f.p := by
  unfold w
  linear_combination f.prod_eq

lemma w_pos : 0 < f.w := by
  rw [f.w_eq, ← f.r_sq]
  exact add_pos f.a_pos (mul_pos f.z_pos (sq_pos_of_pos f.r_pos))

lemma ny : f.v * f.y f.N = -f.w * f.x f.N := by
  rw [f.radical, w]
  ring

lemma mx : (f.a + f.z * f.r) * f.x f.M = f.a := by
  linear_combination -f.m_coords.2

lemma my : (f.a + f.z * f.r) * f.y f.M = -f.v := by
  apply mul_left_cancel₀ f.a_pos.ne'
  linear_combination (f.a + f.z * f.r) * f.m_coords.1 - f.v * f.mx

lemma not_collinear : f.x f.M * f.y f.N ≠ f.x f.N * f.y f.M := by
  intro e
  have eq : (f.a * f.w - f.v ^ 2) * f.x f.N = 0 := by
    linear_combination -(f.a + f.z * f.r) * f.v * e +
      (f.a + f.z * f.r) * f.x f.M * f.ny -
      f.w * f.x f.N * f.mx - f.v * f.x f.N * f.my
  have gt : 0 < f.a * f.w - f.v ^ 2 := by
    rw [f.w_eq]
    have pos : 0 < f.z * f.p := by rw [← f.r_sq]; exact mul_pos f.z_pos (sq_pos_of_pos f.r_pos)
    nlinarith only [pos, mul_pos f.a_pos pos, f.shape]
  exact mul_ne_zero gt.ne' f.nx_ne eq

/-- On AI the circumcircle has roots A and J, where (1 − z)x(J) = a + 1.
The determinant excludes A. -/
lemma meets_axis :
    (∃ X ∈ line[ℝ, f.N, f.M], X ∈ line[ℝ, f.A, f.ω.center] ∧ X ∈ f.Ω) ↔
      (f.a + 1 - (1 - f.z) * f.x f.N) * f.y f.M =
        (f.a + 1 - (1 - f.z) * f.x f.M) * f.y f.N := by
  constructor
  · rintro ⟨X, line, axis, circ⟩
    have hx := f.axis axis
    have eq := f.line_eq line
    rw [hx] at eq
    have nx : f.x X ≠ 0 := by
      intro zero
      rw [zero] at eq
      apply f.not_collinear
      linear_combination -eq
    have root := (f.omega_iff X).mp circ
    rw [q, hx] at root
    have j : (1 - f.z) * f.x X = f.a + 1 := by
      apply mul_right_cancel₀ nx
      linear_combination root
    rw [← j]
    linear_combination -(1 - f.z) * eq
  · intro eq
    obtain ⟨J, j, y⟩ := f.realize ((f.a + 1) / (1 - f.z)) 0
    have nz := (sub_pos.mpr f.z_lt).ne'
    have x : (1 - f.z) * f.x J = f.a + 1 := by rw [j, mul_div_cancel₀ _ nz]
    have nm : f.N ≠ f.M := by
      intro h
      apply f.not_collinear
      rw [h]
    have ai : f.A ≠ f.ω.center := by
      intro h
      have bad := f.incircle.1
      rw [cx, ← h, f.origin.1] at bad
      norm_num at bad
    refine ⟨J, f.join nm ?_, f.join ai ?_, (f.omega_iff J).mpr ?_⟩
    · rw [y]
      rw [← x] at eq
      apply mul_left_cancel₀ nz
      linear_combination -eq
    · have iy := f.axis (right_mem_affineSpan_pair ℝ f.A f.ω.center)
      rw [y, f.origin.2, iy]
      ring
    · rw [q, y, ← x]
      ring

lemma n_equation :
    ((1 - f.z) * f.v ^ 2 + f.z * f.w ^ 2) * f.x f.N = (1 - f.z * f.p) * f.v ^ 2 := by
  have n := (f.omega_iff _).mp f.omegaN
  unfold q at n
  apply mul_right_cancel₀ f.nx_ne
  linear_combination f.v ^ 2 * n +
    (f.v ^ 2 - f.z * (f.v * f.y f.N - f.w * f.x f.N)) * f.ny -
    f.x f.N * f.v ^ 2 * f.w_eq

lemma left_test :
    (∃ X ∈ line[ℝ, f.N, f.M], X ∈ line[ℝ, f.A, f.ω.center] ∧ X ∈ f.Ω) ↔
      test f.a f.z f.r = 0 := by
  let b := f.a + f.z * f.r
  let u := f.a + 1
  let c := 1 - f.z * f.p
  let d := (1 - f.z) * f.v ^ 2 + f.z * f.w ^ 2
  have deq : d * f.x f.N = c * f.v ^ 2 := f.n_equation
  have pos : 0 < d := add_pos (mul_pos (sub_pos.mpr f.z_lt) (sq_pos_of_ne_zero f.v_nonzero))
    (mul_pos f.z_pos (sq_pos_of_pos f.w_pos))
  have ne : c ≠ 0 := by
    intro zero
    rw [zero, zero_mul] at deq
    exact mul_ne_zero pos.ne' f.nx_ne deq
  have step : (1 - f.z) * f.v ^ 2 + u * f.z * f.w -
      c * (u * b - (1 - f.z) * f.a) = u * f.z * test f.a f.z f.r := by
    unfold test u b c w
    rw [f.r_sq]
    linear_combination -(1 - f.z) * f.shape
  let L := f.v ^ 2 * (u - (1 - f.z) * f.x f.N) -
    f.w * f.x f.N * (u * b - (1 - f.z) * f.a)
  have id : c * L = f.w * f.x f.N * u * f.z * test f.a f.z f.r := by
    have diff : u - c = f.w := by unfold u c; linarith only [f.w_eq]
    unfold d at deq
    unfold L
    linear_combination -u * deq + f.w * f.x f.N * step +
      (1 - f.z) * f.v ^ 2 * f.x f.N * diff
  have det : L = -(f.v * b) * ((u - (1 - f.z) * f.x f.N) * f.y f.M -
      (u - (1 - f.z) * f.x f.M) * f.y f.N) := by
    unfold L b
    linear_combination f.v * (u - (1 - f.z) * f.x f.N) * f.my -
      (f.a + f.z * f.r) * (u - (1 - f.z) * f.x f.M) * f.ny -
      (1 - f.z) * f.w * f.x f.N * f.mx
  have bp := add_pos f.a_pos (mul_pos f.z_pos f.r_pos)
  have up := add_pos f.a_pos zero_lt_one
  rw [f.meets_axis, ← sub_eq_zero]
  rw [det] at id
  have bv : -(f.v * b) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero f.v_nonzero bp.ne')
  have coef : f.w * f.x f.N * u * f.z ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero f.w_pos.ne' f.nx_ne) up.ne') f.z_pos.ne'
  rw [← mul_eq_zero_iff_left bv, ← mul_eq_zero_iff_left ne, id, mul_eq_zero_iff_left coef]

/-! ### Intersecting HB and GC -/

def m := f.z * (f.g + 1)
def n := f.z * (f.h + 1)
def b₀ := f.z * (f.g + 1) * (f.h + 1)

lemma g_gt : 1 < f.g := f.g_coords.2

lemma m_pos : 0 < f.m := mul_pos f.z_pos (by linarith [f.g_gt])
lemma b₀_pos : 0 < f.b₀ := mul_pos f.m_pos (by linarith [f.h_gt])

lemma HB (T : Point) : T ∈ line[ℝ, f.H, f.B] ↔
    f.m * (f.y T + f.h) = (1 - f.m) * (f.x T - 1) := by
  have ne : f.H ≠ f.B := by
    intro eq
    have h := f.h_coords
    rw [eq] at h
    linarith [f.b.2.2]
  rw [show T ∈ line[ℝ, f.H, f.B] ↔ _ from ⟨f.line_eq, f.join ne⟩,
    f.h_coords, f.b.2.1, show f.y f.H = -f.h by simp [h]]
  have b : f.x f.B = 1 + f.m * (f.h - 1) := by unfold m; linarith only [f.factors.1]
  rw [b]
  constructor
  · intro eq
    apply mul_left_cancel₀ (sub_pos.mpr f.h_gt).ne'
    linear_combination eq
  · intro eq
    linear_combination (f.h - 1) * eq

lemma GC (T : Point) : T ∈ line[ℝ, f.G, f.C] ↔
    f.n * (f.y T - f.g) = (f.n - 1) * (f.x T - 1) := by
  have ne : f.G ≠ f.C := by
    intro eq
    have h := f.g_coords.1
    rw [eq] at h
    linarith [f.c.2.2]
  rw [show T ∈ line[ℝ, f.G, f.C] ↔ _ from ⟨f.line_eq, f.join ne⟩,
    f.g_coords.1, f.c.2.1, show f.y f.G = f.g from rfl]
  have c : f.x f.C = 1 + f.n * (f.g - 1) := by unfold n; linarith only [f.factors.2]
  rw [c]
  constructor
  · intro eq
    apply mul_left_cancel₀ (sub_pos.mpr f.g_gt).ne'
    linear_combination eq
  · intro eq
    linear_combination (f.g - 1) * eq

lemma width : f.b₀ = f.a + 2 * f.z + f.s := by
  unfold b₀ s
  linear_combination f.roots.2

lemma slope : f.m + f.n - 2 * f.m * f.n = den f.a f.z f.s := by
  unfold m n den
  have w := f.width
  unfold b₀ at w
  have eq : f.z * (f.g + f.h) = f.s := rfl
  linear_combination eq - 2 * f.z * w

/-- Eliminate y from the two lines. Given the first line, the resulting
equation for x is equivalent to the second line. -/
lemma intercept {T : Point} (hb : T ∈ line[ℝ, f.H, f.B]) :
    T ∈ line[ℝ, f.G, f.C] ↔ den f.a f.z f.s * (f.x T - 1) = f.s * f.b₀ := by
  have one := (f.HB T).mp hb
  have size : f.s * f.b₀ = f.m * f.n * (f.g + f.h) := by unfold s b₀ m n; ring
  rw [f.GC, ← f.slope, size]
  constructor
  · intro two
    linear_combination f.m * two - f.n * one
  · intro eq
    apply mul_left_cancel₀ f.m_pos.ne'
    linear_combination eq + f.n * one

lemma gamma_recenter (T : Point) :
    T ∈ f.Γ ↔ (1 - f.z) * (f.x T - 1) ^ 2 + f.z * (f.y T + f.h) * (f.y T - f.g) =
      (f.a + 2 * f.z + f.r) * (f.x T - 1) := by
  rw [f.gamma_iff, q]
  constructor
  · intro eq
    linear_combination eq - f.y T * f.roots.1 - f.roots.2
  · intro eq
    linear_combination eq + f.y T * f.roots.1 + f.roots.2

def j := (1 - f.z) * f.b₀ - (1 - f.m) * (1 - f.n)

lemma simplify_j :
    (1 - f.a - 2 * f.z) * den f.a f.z f.s + f.j * f.s = 2 * f.a ^ 2 := by
  have jEq : f.j = (1 - 2 * f.z) * f.b₀ + f.s + 2 * f.z - 1 := by
    unfold j s b₀ m n
    ring
  rw [jEq, f.width, den]
  linear_combination 2 * (1 - f.z) * f.disc - 2 * f.z * f.prod_eq

/-- Multiplying the equations of the two secants eliminates the product
(y + h)(y − g) in the equation of Γ. -/
lemma cross_power {T : Point} (hb : T ∈ line[ℝ, f.H, f.B]) (gc : T ∈ line[ℝ, f.G, f.C]) :
    T ∈ f.Γ ↔ 2 * f.a ^ 2 = (1 + f.r) * den f.a f.z f.s := by
  have first := (f.HB T).mp hb
  have second := (f.GC T).mp gc
  have x := (f.intercept hb).mp gc
  have nz := mul_ne_zero f.s_pos.ne' f.b₀_pos.ne'
  have both : den f.a f.z f.s * (f.x T - 1) ≠ 0 := x.symm ▸ nz
  have d := left_ne_zero_of_mul both
  have t := right_ne_zero_of_mul both
  have mn : f.m * f.n = f.z * f.b₀ := by unfold m n b₀; ring
  have prod : f.z * f.b₀ * (f.y T + f.h) * (f.y T - f.g) =
      (1 - f.m) * (f.n - 1) * (f.x T - 1) ^ 2 := by
    rw [← mn]
    linear_combination f.n * (f.y T - f.g) * first + (1 - f.m) * (f.x T - 1) * second
  have key : T ∈ f.Γ ↔ f.j * (f.x T - 1) = f.b₀ * (f.a + 2 * f.z + f.r) := by
    rw [f.gamma_recenter, j]
    constructor
    · intro eq
      apply mul_right_cancel₀ t
      linear_combination f.b₀ * eq - prod
    · intro eq
      apply mul_left_cancel₀ f.b₀_pos.ne'
      linear_combination (f.x T - 1) * eq + prod
  rw [key]
  constructor
  · intro eq
    apply mul_left_cancel₀ f.b₀_pos.ne'
    linear_combination den f.a f.z f.s * eq - f.j * x - f.b₀ * f.simplify_j
  · intro eq
    apply mul_left_cancel₀ d
    linear_combination f.b₀ * eq + f.j * x + f.b₀ * f.simplify_j

lemma right_test :
    (∃ T ∈ line[ℝ, f.H, f.B], T ∈ line[ℝ, f.G, f.C] ∧ T ∈ f.Γ) ↔
      2 * f.a ^ 2 = (1 + f.r) * den f.a f.z f.s := by
  constructor
  · rintro ⟨T, hb, gc, g⟩
    exact (f.cross_power hb gc).mp g
  · intro eq
    have dn : den f.a f.z f.s ≠ 0 := by
      intro zero
      rw [zero, mul_zero] at eq
      exact mul_ne_zero two_ne_zero (pow_ne_zero 2 f.a_pos.ne') eq
    let t := f.s * f.b₀ / den f.a f.z f.s
    obtain ⟨T, x, y⟩ := f.realize (1 + t) ((1 - f.m) * t / f.m - f.h)
    have hx : f.x T - 1 = t := by rw [x]; ring
    have hb : T ∈ line[ℝ, f.H, f.B] := by
      rw [f.HB, hx, y, sub_add_cancel, mul_div_cancel₀ _ f.m_pos.ne']
    have gc : T ∈ line[ℝ, f.G, f.C] := by
      rw [f.intercept hb, hx]
      exact mul_div_cancel₀ _ dn
    exact ⟨T, hb, gc, (f.cross_power hb gc).mpr eq⟩

end Figure

public theorem solution (f : Figure) :
    (∃ X ∈ line[ℝ, f.N, f.M], X ∈ line[ℝ, f.A, f.ω.center] ∧ X ∈ f.Ω) ↔
    (∃ T ∈ line[ℝ, f.H, f.B], T ∈ line[ℝ, f.G, f.C] ∧ T ∈ f.Γ) :=
  f.left_test.trans (f.same_test.trans f.right_test.symm)

end

end Bariz.Turkey.TST2025.P6
