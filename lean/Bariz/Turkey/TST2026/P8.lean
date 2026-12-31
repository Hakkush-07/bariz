module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2026, Problem 8

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3804645p37636457) ·
[Author's solution](https://hakan-karakus.com/problems#2026-turkiye-tst-p8)

## Restatement

Let $P$ lie on the circumcircle of triangle $ABC$. Choose points $D,K$ on the
line $AB$ and $E,L$ on the line $AC$ so that $PKDLE$ is a cyclic pentagon.
Let $U$ be the second intersection of $(PBD)$ and $(PCL)$, and let $V$ be
the second intersection of $(PCE)$ and $(PBK)$. Put $X=BE\cap DV$ and
$Y=CD\cap EU$. Prove that $XL,YK,BC$ are concurrent.

## Solution

We use directed angles modulo $180^\circ$, and denote the angle from a line $a$ to a
line $b$ by $(a,b)$.

![The intersections U, V, X, Y and T](../../../../static/figures/tst2026-p8.png)

**Claim 1.** The points $D,L,U$ are collinear, as are $K,V,E$.

*Proof.* Since $PCUL$, $ABPC$ and $PBDU$ are cyclic, we have

$$
\angle PUL=\angle PCL=\angle PBD=\angle PUD.
$$

Similarly, $\angle PVK=\angle PBK=\angle PCE=\angle PVE$. $\square$

**Claim 2.** The lines $BV$ and $CU$ meet at a point $T$ lying on both $(PBD)$ and
$(PCE)$.

*Proof.* By Claim 1 and the given cyclic quadrilaterals,
$$
\begin{aligned}
(BV,CU)&=\angle BVE+(EK,DL)+\angle LUC\\
&=\angle BPK+(EK,DL)+\angle LPC\\
&=\angle BPC+\angle LPK+(EK,DL)\\
&=(AB,AC)+(DL,AB)+(EK,DL)\\
&=(EK,AC)=(AB,DL).
\end{aligned}
$$
The last equality follows from the cyclicity of $KDLE$. In particular $BV$ and $CU$
are not parallel. We have $\angle BTU=\angle BDU$ and $\angle VTC=\angle VEC$. Thus
$T$ lies on $(BDU)=(PBD)$ and $(VEC)=(PCE)$. $\square$

**Claim 3.** The points $D,E,T$ are collinear.

*Proof.* By Claim 2, $\angle DTP=\angle DBP=\angle ECP=\angle ETP$. $\square$

Let $S=UV\cap BC$. Apply Desargues' theorem to triangles $BCE$ and $VUD$. Since $BV$,
$CU$ and $ED$ are concurrent, the points $BC\cap VU=S$, $BE\cap VD=X$ and $CE\cap
UD=L$ are collinear.

Applying Desargues' theorem to triangles $BCD$ and $VUE$ in the same way gives the
collinearity of $S,Y,K$. Hence $XL,YK$ and $BC$ are concurrent at $S$. $\square$

## Formalization

We give a coordinate version of the incidence argument in the author's
solution. Use homogeneous barycentrics $(z,x,y)$ with respect to $A,B,C$.
Write $D=(d,1,0)$, $K=(k,1,0)$, $E=(e,0,1)$, $L=(l,0,1)$ and $P=(1,p,q)$.
These normalizations are possible since none of the four side points is
$A$ and $P$ is off $BC$. Use coordinate sum one for $U,V$.

Put $u=AB^2,v=AC^2,w=BC^2$. The circumcircle has equation
$$H=uzx+vzy+wxy=0.$$
In general a circle has equation $H=(az+bx+cy)(z+x+y)$, obtained by
expanding its squared distance equation. On $AB$ the pentagon circle
cuts out the quadratic $uz=(az+b)(z+1)$ with roots $d,k$. Comparing
coefficients on both sides of the triangle and substituting $P$ gives
$$u=a(1+d)(1+k),\quad v=a(1+l)(1+e),\quad 1+dkp+elq=0.$$

At $U=(z,x,y)$ the two circle equations become
$$q(1+d)H=u(qz-y),\qquad p(1+l)H=v(pz-x).$$
Here $H\ne0$, since otherwise $U=P$. Multiply the equations by $px,qy$
respectively and add. Using $H(P)=0$ gives $z=dx+ly$, so $U$ lies on $DL$.
Eliminating $H$ instead gives
$$(1-dp-lq)(eqx-kpy)=0.$$
Since $P$ is off $DL$, we get $eqx_U=kpy_U$. Likewise $V$ lies on $KE$
and $lqx_V=dpy_V$.

The intersections defining $X,Y$ now give
$$lqx_X=(d-k)py_X,\qquad kpy_Y=(e-l)qx_Y.$$
Consequently both $LX$ and $KY$ contain the point
$$S=(0,(d-k)p,(l-e)q)$$
of $BC$. Its last two coordinates have the same strict sign. Indeed $P,K$
are on the same side of $AC$, $P,E$ on the same side of $AB$, and $K,E$
on the same side of $DL$, by the stated cyclic order. Thus $S$ is finite.
-/

namespace Bariz.Turkey.TST2026.P8

/-- Homogeneous barycentric coordinates with respect to ABC. -/
public structure Point where
  z : ℝ
  x : ℝ
  y : ℝ

@[expose] public def B : Point := ⟨0, 1, 0⟩
@[expose] public def C : Point := ⟨0, 0, 1⟩
@[expose] public def ab (d : ℝ) : Point := ⟨d, 1, 0⟩
@[expose] public def ac (e : ℝ) : Point := ⟨e, 0, 1⟩
@[expose] public def P (p q : ℝ) : Point := ⟨1, p, q⟩
@[expose] public def total (W : Point) := W.z + W.x + W.y

@[expose] public def line (R S W : Point) : Prop :=
  R.z * (S.x * W.y - S.y * W.x) + R.x * (S.y * W.z - S.z * W.y) +
    R.y * (S.z * W.x - S.x * W.z) = 0

/-- H = 0 is the circumcircle of ABC, with u = AB², v = AC², w = BC².
Any other circle differs from this equation by an affine linear form. -/
@[expose] public def H (u v w : ℝ) (W : Point) :=
  u * W.z * W.x + v * W.z * W.y + w * W.x * W.y

@[expose] public def On (u v w a b c : ℝ) (W : Point) : Prop :=
  H u v w W = (a * W.z + b * W.x + c * W.y) * total W

@[expose] public def Cyclic (u v w : ℝ) (R S T W : Point) : Prop :=
  ∃ a b c, On u v w a b c R ∧ On u v w a b c S ∧ On u v w a b c T ∧ On u v w a b c W

/-- U and V are normalized to have coordinate sum one. -/
@[expose] public def Second (u v w p q d l : ℝ) (U : Point) : Prop :=
  total U = 1 ∧ ¬(U.x = p * U.z ∧ U.y = q * U.z) ∧
  Cyclic u v w (P p q) B (ab d) U ∧ Cyclic u v w (P p q) C (ac l) U

/-- We use two side tests from the cyclic order. P and K are on the same
side of AC and P and E on the same side of AB. K and E are on the same side
of DL. Clearing the coordinate sums in these tests gives the inequalities. -/
public structure Figure (u v w p q d k e l : ℝ) (U V X Y : Point) : Prop where
  lengths : u ≠ 0 ∧ v ≠ 0
  base : H u v w (P p q) = 0
  finiteP : total (P p q) ≠ 0
  off : p ≠ 0 ∧ q ≠ 0
  distinct : d ≠ 0 ∧ k ≠ 0 ∧ e ≠ 0 ∧ l ≠ 0
  sides : 0 < (p * (1 + k)) * (q * (1 + e))
  chord : 0 < ((k - d) * (1 + k)) * ((e - l) * (1 + e))
  pentagon : ∃ a b c, On u v w a b c (P p q) ∧ On u v w a b c (ab k) ∧
    On u v w a b c (ab d) ∧ On u v w a b c (ac l) ∧ On u v w a b c (ac e)
  offDL : ¬line (ab d) (ac l) (P p q)
  offKE : ¬line (ab k) (ac e) (P p q)
  meetU : Second u v w p q d l U
  meetV : Second u v w p q k e V
  meetX : line B (ac e) X ∧ line (ab d) V X
  meetY : line C (ab d) Y ∧ line (ac e) U Y

variable {u v w p q d k e l a b c : ℝ} {U V X Y : Point}

/-- Restricting a circle to AB gives a quadratic with roots d and k. -/
lemma intercepts (ne : d ≠ k) (hd : u * d = (a * d + b) * (d + 1))
    (hk : u * k = (a * k + b) * (k + 1)) :
    u = a * (1 + d) * (1 + k) ∧ b = a * d * k := by
  have hb : b = a * d * k := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
    linear_combination k * hd - d * hk
  refine ⟨?_, hb⟩
  apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
  linear_combination hd - hk + (d - k) * hb

lemma pentagon_eq (h : Figure u v w p q d k e l U V X Y) :
    ∃ a : ℝ, a ≠ 0 ∧ u = a * (1 + d) * (1 + k) ∧ v = a * (1 + l) * (1 + e) ∧
      1 + d * k * p + e * l * q = 0 := by
  obtain ⟨a, b, c, hp, hk, hd, hl, he⟩ := h.pentagon
  have ne : d ≠ k := by
    intro eq
    have z := h.chord
    rw [eq, sub_self, zero_mul, zero_mul] at z
    exact lt_irrefl _ z
  have ne' : l ≠ e := by
    intro eq
    have z := h.chord
    rw [eq, sub_self, zero_mul, mul_zero] at z
    exact lt_irrefl _ z
  simp only [On, H, ab, ac, total, mul_zero, mul_one, zero_add, add_zero] at hk hd hl he
  obtain ⟨hu, hb⟩ := intercepts ne hd hk
  obtain ⟨hv, hc⟩ := intercepts ne' hl he
  have nz : a ≠ 0 := by
    intro z
    rw [z, zero_mul, zero_mul] at hu
    exact h.lengths.1 hu
  unfold On at hp
  rw [h.base] at hp
  have rel := (mul_eq_zero.mp hp.symm).resolve_right h.finiteP
  simp only [P, hb, hc, mul_one] at rel
  refine ⟨a, nz, hu, hv, ?_⟩
  apply mul_left_cancel₀ nz
  linear_combination rel

lemma pencil {x z t : ℝ} (nd : d ≠ 0) (hd : u * d = (a * d) * (d + 1))
    (hp : a + c * q = 0) (ht : t = a * z + c * x) :
    q * (1 + d) * t = u * (q * z - x) := by
  have eq : u = a * (1 + d) := by
    apply mul_right_cancel₀ nd
    linear_combination hd
  rw [ht, eq]
  linear_combination (1 + d) * x * hp

/-- The circle equations for PBD and PCL, evaluated at U. -/
lemma pencils (base : H u v w (P p q) = 0) (fin : total (P p q) ≠ 0)
    (nd : d ≠ 0) (nl : l ≠ 0) (meet : Second u v w p q d l U) :
    q * (1 + d) * H u v w U = u * (q * U.z - U.y) ∧
    p * (1 + l) * H u v w U = v * (p * U.z - U.x) := by
  obtain ⟨one, _, ⟨a, b, c, hp, hb, hd, hu⟩, ⟨r, s, t, gp, gc, gl, gu⟩⟩ := meet
  unfold On at hp gp hu gu
  rw [base] at hp gp
  have first := (mul_eq_zero.mp hp.symm).resolve_right fin
  have second := (mul_eq_zero.mp gp.symm).resolve_right fin
  simp only [On, H, B, C, total, mul_zero, mul_one, zero_add, add_zero] at hb gc
  subst b t
  rw [one, mul_one] at hu gu
  simp only [On, H, total, ab, ac, P, mul_zero, zero_mul, mul_one, zero_add, add_zero]
    at hd gl first second hu gu
  exact ⟨pencil nd hd first hu, pencil nl gl second gu⟩

/-- Eliminate the two linear factors using the circumcircle equation
of ABC. The factor H(U) can vanish only at the first intersection P. -/
lemma on_chord (base : H u v w (P p q) = 0) (nu : u ≠ 0) (nv : v ≠ 0)
    (np : p ≠ 0) (nq : q ≠ 0) (one : total U = 1)
    (other : ¬(U.x = p * U.z ∧ U.y = q * U.z))
    (h₁ : q * (1 + d) * H u v w U = u * (q * U.z - U.y))
    (h₂ : p * (1 + l) * H u v w U = v * (p * U.z - U.x)) :
    U.z = d * U.x + l * U.y := by
  have nz : H u v w U ≠ 0 := by
    intro z
    rw [z, mul_zero] at h₁ h₂
    exact other ⟨(sub_eq_zero.mp ((mul_eq_zero.mp h₂.symm).resolve_left nv)).symm,
      (sub_eq_zero.mp ((mul_eq_zero.mp h₁.symm).resolve_left nu)).symm⟩
  have eq : p * q * H u v w U = p * U.x * (u * (q * U.z - U.y)) +
      q * U.y * (v * (p * U.z - U.x)) := by
    simp only [H, P] at base ⊢
    linear_combination U.x * U.y * base
  rw [← h₁, ← h₂] at eq
  unfold total at one
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero np nq) nz)
  linear_combination eq + p * q * H u v w U * one

/-- The radical axis through P and U fixes the ratio of U's last two
coordinates. Swapping D with K and L with E gives the corresponding ratio for V. -/
lemma ratio (nu : u ≠ 0) (nv : v ≠ 0) (base : H u v w (P p q) = 0)
    (fin : total (P p q) ≠ 0) (np : p ≠ 0) (nq : q ≠ 0)
    (nd : d ≠ 0) (nl : l ≠ 0) (na : a ≠ 0)
    (hu : u = a * (1 + d) * (1 + k)) (hv : v = a * (1 + l) * (1 + e))
    (rel : 1 + d * k * p + e * l * q = 0) (off : ¬line (ab d) (ac l) (P p q))
    (meet : Second u v w p q d l U) :
    U.z = d * U.x + l * U.y ∧ e * q * U.x = k * p * U.y := by
  obtain ⟨h₁, h₂⟩ := pencils base fin nd nl meet
  have chord := on_chord base nu nv np nq meet.1 meet.2.1 h₁ h₂
  have left : q * H u v w U = a * (1 + k) * (q * U.z - U.y) := by
    have nz : 1 + d ≠ 0 := by intro z; rw [hu, z, mul_zero, zero_mul] at nu; contradiction
    rw [hu] at h₁ ⊢
    apply mul_left_cancel₀ nz
    linear_combination h₁
  have right : p * H u v w U = a * (1 + e) * (p * U.z - U.x) := by
    have nz : 1 + l ≠ 0 := by intro z; rw [hv, z, mul_zero, zero_mul] at nv; contradiction
    rw [hv] at h₂ ⊢
    apply mul_left_cancel₀ nz
    linear_combination h₂
  have ne : 1 - d * p - l * q ≠ 0 := by
    intro eq
    apply off
    simp only [line, ab, ac, P]
    linear_combination eq
  refine ⟨chord, ?_⟩
  apply mul_left_cancel₀ (mul_ne_zero na ne)
  rw [chord] at left right
  linear_combination q * right - p * left - a * (q * U.x - p * U.y) * rel

lemma nonzero_coords (ne : e ≠ 0) (nk : k ≠ 0) (np : p ≠ 0) (nq : q ≠ 0)
    (one : total U = 1) (chord : U.z = d * U.x + l * U.y)
    (eq : e * q * U.x = k * p * U.y) : U.x ≠ 0 ∧ U.y ≠ 0 := by
  have nz : ¬(U.x = 0 ∧ U.y = 0) := by
    rintro ⟨x, y⟩
    simp [total, chord, x, y] at one
  constructor
  · intro x
    rw [x, mul_zero] at eq
    exact nz ⟨x, (mul_eq_zero.mp eq.symm).resolve_left (mul_ne_zero nk np)⟩
  · intro y
    rw [y, mul_zero] at eq
    exact nz ⟨(mul_eq_zero.mp eq).resolve_left (mul_ne_zero ne nq), y⟩

/-- Intersecting BE with DV and CD with EU. -/
lemma cross_X (nd : d ≠ 0) (ny : V.y ≠ 0)
    (chord : V.z = k * V.x + e * V.y) (r : l * q * V.x = d * p * V.y)
    (hx : line B (ac e) X ∧ line (ab d) V X) :
    X.z = e * X.y ∧ l * q * X.x = (d - k) * p * X.y := by
  obtain ⟨a, b⟩ := hx
  simp only [line, B, ab, ac] at a b
  have eq : X.z = e * X.y := by linear_combination a
  refine ⟨eq, ?_⟩
  rw [eq, chord] at b
  apply mul_left_cancel₀ (mul_ne_zero nd ny)
  linear_combination -(l * q) * b + (d - k) * X.y * r

lemma cross_Y (ne : e ≠ 0) (nx : U.x ≠ 0)
    (chord : U.z = d * U.x + l * U.y) (r : e * q * U.x = k * p * U.y)
    (hy : line C (ab d) Y ∧ line (ac e) U Y) :
    Y.z = d * Y.x ∧ k * p * Y.y = (e - l) * q * Y.x := by
  obtain ⟨a, b⟩ := hy
  simp only [line, C, ab, ac] at a b
  have eq : Y.z = d * Y.x := by linear_combination -a
  refine ⟨eq, ?_⟩
  rw [eq, chord] at b
  apply mul_left_cancel₀ (mul_ne_zero ne nx)
  linear_combination (k * p) * b - (e - l) * Y.x * r

/-- The cyclic order ensures that the intersection on BC is finite. -/
lemma finite_meet (h : Figure u v w p q d k e l U V X Y) :
    (d - k) * p + (l - e) * q ≠ 0 := by
  have pos := mul_pos h.sides h.chord
  have sign : 0 < (d - k) * p * ((l - e) * q) := by
    have eq : p * (1 + k) * (q * (1 + e)) * ((k - d) * (1 + k) * ((e - l) * (1 + e))) =
        (d - k) * p * ((l - e) * q) * ((1 + k) * (1 + e)) ^ 2 := by ring
    rw [eq] at pos
    exact pos_of_mul_pos_left pos (sq_nonneg _)
  intro eq
  rw [eq_neg_of_add_eq_zero_left eq] at sign
  nlinarith [sq_nonneg ((l - e) * q)]

public theorem solution (h : Figure u v w p q d k e l U V X Y) :
    ∃ S : Point, total S ≠ 0 ∧ line B C S ∧ line (ac l) X S ∧ line (ab k) Y S := by
  obtain ⟨nd, nk, ne, nl⟩ := h.distinct
  obtain ⟨np, nq⟩ := h.off
  obtain ⟨nu, nv⟩ := h.lengths
  obtain ⟨a, na, hu, hv, rel⟩ := pentagon_eq h
  obtain ⟨ud, ur⟩ := ratio nu nv h.base h.finiteP np nq nd nl na hu hv rel h.offDL h.meetU
  obtain ⟨ve, vr⟩ := ratio (k := d) (e := l) nu nv h.base h.finiteP np nq nk ne
    na (by rw [hu]; ring) (by rw [hv]; ring) (by linear_combination rel) h.offKE h.meetV
  have nx := (nonzero_coords ne nk np nq h.meetU.1 ud ur).1
  have ny := (nonzero_coords nl nd np nq h.meetV.1 ve vr).2
  obtain ⟨xz, xr⟩ := cross_X nd ny ve vr h.meetX
  obtain ⟨yz, yr⟩ := cross_Y ne nx ud ur h.meetY
  refine ⟨⟨0, (d - k) * p, (l - e) * q⟩, ?_, ?_, ?_, ?_⟩
  · simpa only [total, zero_add] using finite_meet h
  · simp [line, B, C]
  · simp only [line, ac, xz]
    linear_combination (l - e) * xr
  · simp only [line, ab, yz]
    linear_combination (k - d) * yr

end Bariz.Turkey.TST2026.P8
