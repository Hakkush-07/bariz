module

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey Olympic Revenge 2023, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3027088p27225725)

## Restatement

In triangle $ABC$, let $D$ vary on segment $BC$. Points $E,F$ on segments
$AC,AB$ satisfy $BF=BD$ and $CE=CD$. The circles $(AEF)$ and $(ABC)$
meet again at $S$. Lines $EF$ and $BC$ meet at $P$, and circles $(PDS)$
and $(AEF)$ meet again at $Q$. Prove that the isogonal conjugate of $Q$
with respect to $ABC$ lies on a fixed circle.

Proposed by Serdar Bozdag

## Solution

First, $A,D,Q$ are collinear. Indeed, by the spiral similarity at $S$
taking $EF$ to $CB$, the points $P,S,F,B$ are concyclic. Thus, using
directed angles,
$$
\angle SQD=\angle SPD=\angle SFB=\angle SQA.
$$

Let $a=BC,b=CA,c=AB$. Work in barycentric coordinates and put
$$
T=x+y+z,\qquad H=a^2yz+b^2zx+c^2xy.
$$
Write $D=(0,s,t)$ with $s+t=1$ and $Q=(x,y,z)$. Put $u=c\cdot BF=act$
and $v=b\cdot CE=abs$. The circle $(AEF)$ has equation $H=(uy+vz)T$,
as we see by substituting its three points. Now $ty=sz$, so
$$
(y+z)(uy+vz)=a(b+c)yz.
$$
For the isogonal conjugate $Y=(\alpha,\beta,\gamma)=(a^2/x,b^2/y,c^2/z)$,
we have $xyz\,T(Y)=H(Q)$ and $H(Y)=\alpha\beta\gamma\,T(Q)$. Hence
$$
(b+c)H(Y)=a(c^2\beta+b^2\gamma)T(Y).
$$
This is a fixed circle through $A$. In fact, it is the image of $(ABC)$
under the homothety with center $A$ and ratio $1-a/(b+c)$. $\square$

The original wording permits $D$ anywhere on line $BC$. For exterior
points we must instead use $u=ac|t|$ and $v=ab|s|$. The same proof then
replaces $b+c$ by $b\,\mathrm{sgn}(s)+c\,\mathrm{sgn}(t)$. A zero
coefficient gives a line for finite points. Even when both loci are circles,
they need not agree. For example, take $(a,b,c)=(3,5,4)$. For $-2/3<t<0$ the
two points $E,F$ still lie on the segments, but the ratio is now $-2$,
whereas for $0<t<1$ it is $2/3$. In each interval different lines $AD$
give different conjugates, so a single circle cannot work for both.

## Formalization

Here is the coordinate form of the first step. Put $U=c^2-u$, $V=b^2-v$,
$\delta=Uv-Vu$. Then $P=(0,p,1-p)$ lies on $EF$ precisely when
$p\delta=vU$. The common chord $AS$ is $uy+vz=0$, so we may take
$S=(X,v,-u)$, with $X\delta=a^2uv$ by the circumcircle equation.
The circle through $P,D$ has equation
$$
H=(mx+a^2t(1-p)y+a^2spz)T
$$
for some $m$, since on $BC$ it cuts out just $P,D$. Substituting $S$
gives $m=sU+tV$. Eliminating $x$ from the radical axis and $(AEF)$ gives
$$
(ty-sz)(uy+vz)\big((bU-cV)^2+(a^2-(b-c)^2)UV\big)=0.
$$
The last factor is positive, and the second would give $Q=S$.
-/

namespace Bariz.Turkey.Revenge2023.P6

public structure Point where
  x : ℝ
  y : ℝ
  z : ℝ

@[expose] public def T (Q : Point) := Q.x + Q.y + Q.z

@[expose] public def H (a b c : ℝ) (Q : Point) :=
  a ^ 2 * Q.y * Q.z + b ^ 2 * Q.z * Q.x + c ^ 2 * Q.x * Q.y

@[expose] public def isogonal (a b c : ℝ) (Q Y : Point) :=
  Q.x * Y.x = a ^ 2 ∧ Q.y * Y.y = b ^ 2 ∧ Q.z * Y.z = c ^ 2

/-- For d ≠ 0 this is the image of the circumcircle by a homothety at A of ratio 1 − a/d. -/
@[expose] public def fixedCircle (a b c d : ℝ) (Y : Point) :=
  d * H a b c Y = a * (c ^ 2 * Y.y + b ^ 2 * Y.z) * T Y

/-- P = (0,p,1-p), D = (0,s,t), S = (X,v,-u).
The two circles use the same quadratic part H. -/
public structure Figure (a b c s t u v U V p X m : ℝ) (Q : Point) : Prop where
  sides : 0 < a ∧ 0 < b ∧ 0 < c ∧ b < a + c ∧ c < a + b ∧ a < b + c
  base : s + t = 1
  segments : 0 < u ∧ 0 < v ∧ 0 < U ∧ 0 < V
  lengths : U = c ^ 2 - u ∧ V = b ^ 2 - v
  lineEF : p * (U * v - V * u) = v * U
  circumcircle : X * (U * v - V * u) = a ^ 2 * u * v
  throughS : m * X + a ^ 2 * t * (1 - p) * v - a ^ 2 * s * p * u = 0
  onAEF : H a b c Q = (u * Q.y + v * Q.z) * T Q
  onPDS : H a b c Q = (m * Q.x + a ^ 2 * t * (1 - p) * Q.y + a ^ 2 * s * p * Q.z) * T Q
  finite : T Q ≠ 0
  other : ¬(X * Q.y = Q.x * v ∧ u * Q.y + v * Q.z = 0)

variable {a b c s t u v U V p X m : ℝ} {Q Y : Point}

lemma circle_coefficient (h : Figure a b c s t u v U V p X m Q) :
    m = s * U + t * V := by
  obtain ⟨hu, hv, _, _⟩ := h.segments
  have ha := h.sides.1
  apply mul_left_cancel₀ (show a ^ 2 * u * v ≠ 0 by positivity)
  linear_combination (U * v - V * u) * h.throughS - m * h.circumcircle +
    a ^ 2 * (t * v + s * u) * h.lineEF

lemma off_chord (h : Figure a b c s t u v U V p X m Q) (hy : Q.y ≠ 0) :
    u * Q.y + v * Q.z ≠ 0 := by
  intro zero
  apply h.other
  refine ⟨?_, zero⟩
  obtain ⟨hu, hv, _, _⟩ := h.segments
  have ha := h.sides.1
  have hd : U * v - V * u ≠ 0 :=
    (mul_ne_zero_iff.mp (h.circumcircle.symm ▸ (by positivity : a ^ 2 * u * v ≠ 0))).2
  apply mul_left_cancel₀ (mul_ne_zero hd hy)
  have eq := h.onAEF
  rw [zero, zero_mul] at eq
  unfold H at eq
  linear_combination Q.y ^ 2 * h.circumcircle - v ^ 2 * eq +
    v * (a ^ 2 * Q.y + b ^ 2 * Q.x) * zero -
    Q.x * Q.y * v ^ 2 * h.lengths.1 + Q.x * Q.y * u * v * h.lengths.2

lemma collinear (h : Figure a b c s t u v U V p X m Q) (hy : Q.y ≠ 0) :
    t * Q.y = s * Q.z := by
  obtain ⟨_, _, _, lt₁, lt₂, _⟩ := h.sides
  obtain ⟨_, _, hU, hV⟩ := h.segments
  have pos : 0 < (U - V) * (U * v - V * u) + a ^ 2 * U * V := by
    have e : (U - V) * (U * v - V * u) + a ^ 2 * U * V =
        (b * U - c * V) ^ 2 + (a + b - c) * (a + c - b) * U * V := by
      linear_combination (U - V) * (U * h.lengths.2 - V * h.lengths.1)
    rw [e]
    have := sub_pos.mpr lt₁
    have := sub_pos.mpr lt₂
    positivity
  have axis := mul_right_cancel₀ h.finite (h.onPDS.symm.trans h.onAEF)
  rw [circle_coefficient h] at axis
  have circle := h.onAEF
  unfold H T at circle
  have eq : (t * Q.y - s * Q.z) *
      (a ^ 2 * ((1 - p) * U * Q.y - p * V * Q.z) + (V - U) * (u * Q.y + v * Q.z)) = 0 := by
    linear_combination (U * Q.y + V * Q.z) * axis - (s * U + t * V) * circle -
      (U * Q.y + V * Q.z) * (u * Q.y + v * Q.z) * h.base -
      (s * U + t * V) * Q.x * (Q.y * h.lengths.1 + Q.z * h.lengths.2)
  apply mul_left_cancel₀ (mul_ne_zero pos.ne' (off_chord h hy))
  linear_combination -(U * v - V * u) * eq -
    a ^ 2 * (t * Q.y - s * Q.z) * (U * Q.y + V * Q.z) * h.lineEF

/-- The constants r and w are the signed side lengths for the two rays. -/
public theorem family (h : Figure a b c s t u v U V p X m Q)
    (iso : isogonal a b c Q Y) {r w : ℝ} (bf : u = a * r * t) (ce : v = a * w * s) :
    fixedCircle a b c (w + r) Y := by
  obtain ⟨ha, hb, hc, _⟩ := h.sides
  obtain ⟨hx, hy, hz⟩ := iso
  have nx := (mul_ne_zero_iff.mp (hx.trans_ne (by positivity))).1
  have ny := (mul_ne_zero_iff.mp (hy.trans_ne (by positivity))).1
  have nz := (mul_ne_zero_iff.mp (hz.trans_ne (by positivity))).1
  have ad := collinear h ny
  have eq : (Q.y + Q.z) * (u * Q.y + v * Q.z) = a * (w + r) * Q.y * Q.z := by
    rw [bf, ce]
    linear_combination a * (r * Q.y - w * Q.z) * ad + a * (r + w) * Q.y * Q.z * h.base
  have sum : Q.x * Q.y * Q.z * T Y = (u * Q.y + v * Q.z) * T Q := by
    have circle := h.onAEF
    unfold H at circle
    unfold T
    unfold T at circle
    linear_combination circle + Q.y * Q.z * hx + Q.x * Q.z * hy + Q.x * Q.y * hz
  have dual : H a b c Y = Y.x * Y.y * Y.z * T Q := by
    unfold H T
    linear_combination -Y.y * Y.z * hx - Y.x * Y.z * hy - Y.x * Y.y * hz
  have factor : c ^ 2 * Y.y + b ^ 2 * Y.z = Y.y * Y.z * (Q.y + Q.z) := by
    linear_combination -Y.y * hz - Y.z * hy
  unfold fixedCircle
  rw [dual, factor]
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero nx ny) nz)
  linear_combination Y.y * Y.z * ((w + r) * Q.y * Q.z * T Q * hx -
    a * (Q.y + Q.z) * sum - a * T Q * eq)

public theorem solution (h : Figure a b c s t u v U V p X m Q)
    (iso : isogonal a b c Q Y) (bf : u = a * c * t) (ce : v = a * b * s) :
    fixedCircle a b c (b + c) Y :=
  family h iso bf ce

end Bariz.Turkey.Revenge2023.P6
