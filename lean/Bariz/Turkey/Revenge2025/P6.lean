module

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey Olympic Revenge 2025, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3635507p35695160)

Let $O,H$ be the circumcenter and orthocenter of triangle $ABC$. Let $BE,CF$
be the altitudes with $E\in AC$ and $F\in AB$. Let $S$ be the antipode of $A$
on $(ABC)$ and let $ABA'C$ be a parallelogram. The circle with diameter $AH$
meets $(ABC)$ again at $Q$. The tangents to $(ABC)$ at $B,C$ meet at $T$.
Let $AQ$ meet $BC$ at $R$. Pick $L\ne Q$ on $(ABC)$ such that $AL,(AOR),BC$
are concurrent. Let $LH$ meet $(ABC)$ again at $U$ and $SU$ meet $AH$ at $W$.
Show that $OW,(OEF),(QTA')$ are concurrent.

Proposed by bin_sherlo

## Solution

We take $(AH)$ to mean the circle with diameter $AH$. We claim that
the common point is the antipode of $O$ on $(OEF)$.

Take $A=(0,1)$, $B=(b,0)$, $C=(c,0)$ and write $u=b+c$, $v=bc$. Then
$$
2O=(u,1+v),\quad H=(0,-v),\quad S=(u,v),\quad A'=(u,-1).
$$
Write $J=x^2+y^2-ux+v$ and $K=x^2+y^2-(1-v)y-v$. Thus $J=0$ and $K=0$
are the circles with diameters $BC$ and $AH$, both passing through $E,F$.
The circumcircle is $J=(1+v)y$. Subtracting $K=0$ gives $ux=2v(1-y)$
for $AQ$, so $R=(2v/u,0)$. Indeed $u=0$ would force $v=0$ since $R$ is
finite, and then $B=C$. We also have $1+v\ne0$ since the tangents at $B,C$
meet. Solving for $Q$ and intersecting the tangents gives
$$
Q=\frac{v}{u^2+4v^2}(2u(1+v),4v-u^2),\qquad
T=\frac1{2(1+v)}(u(1+v),4v-u^2).
$$

Put $D=u^2+v^2-4v-1$. The equation of $(OEF)$ is
$J+K+\theta(J-K)=0$, where $\theta D=2v(1+v)$ by substitution of $O$.
Hence $D\ne0$ unless $v=0$. In that case $D=0$ would mean $u^2=1$, so
the triangle would be right isosceles at $B$ or $C$, with one of $E,F$
coinciding with $O$. Thus $D\ne0$. Reading off the center, we see that
the antipode of $O$ is
$$
M=\frac{v}{D}(u(1+v),4v-u^2).
$$
In particular $M$ lies on the line from the origin to $T$.
Substituting the coordinates of $Q,T,A',M$ in the determinant with rows
$(x^2+y^2,x,y,1)$ gives zero. Thus $M$ lies on $(QTA')$.

It remains to show that $O,M,W$ are collinear. Let $AL$ meet $BC$ at
$(d,0)$ and write $r=2v/u$. The circle $(AOR)$ has equation
$$
x^2+y^2-(r+d)x-(1+rd)y+rd=0.
$$
Substituting $O$ and clearing denominators gives
$2(u^2-2v+2v^2)d=uD$.

In particular $d\ne0$, so $L$ is off $AH$ and $U\ne A$. Write $x=t(1-y)$
for $AU$. The second intersection of $x=k(1-y)$
with $(ABC)$ is
$$
Z(k)=\frac1{1+k^2}\big(k(1-v+uk),k^2-uk+v\big).
$$
Setting the determinant of $H,Z(d),Z(t)$ equal to zero and canceling
$d-t$ gives
$$
(1+u^2-v^2)dt=2v(1-v+u(d+t)).
$$
Eliminating $d$ and canceling $u^2+(v-1)^2$ yields
$$
ut(u^2-v^2-6v-1)=2v(u^2-4v).
$$
Since $SU\perp AU$, the slope of $SU$ is $t$, so $W=(0,v-ut)$.
The last equality says precisely that $O,M,W$ are collinear. $\square$
-/

namespace Bariz.Turkey.Revenge2025.P6

/-- Homogeneous Cartesian coordinates (x/z,y/z). -/
public structure Point where
  x : ℝ
  y : ℝ
  z : ℝ

@[expose] public def D (u v : ℝ) := u ^ 2 + v ^ 2 - 4 * v - 1
@[expose] public def O (u v : ℝ) : Point := ⟨u, 1 + v, 2⟩
@[expose] public def H (v : ℝ) : Point := ⟨0, -v, 1⟩
@[expose] public def A' (u : ℝ) : Point := ⟨u, -1, 1⟩
@[expose] public def T (u v : ℝ) : Point := ⟨u * (1 + v), 4 * v - u ^ 2, 2 * (1 + v)⟩
@[expose] public def Q (u v : ℝ) : Point :=
  ⟨2 * u * v * (1 + v), v * (4 * v - u ^ 2), u ^ 2 + 4 * v ^ 2⟩
@[expose] public def Z (u v k : ℝ) : Point :=
  ⟨k * (1 - v + u * k), k ^ 2 - u * k + v, 1 + k ^ 2⟩
@[expose] public def W (u v t : ℝ) : Point := ⟨0, v - u * t, 1⟩
@[expose] public def M (u v : ℝ) : Point :=
  ⟨u * v * (1 + v), v * (4 * v - u ^ 2), D u v⟩

@[expose] public def det (A B C : Point) :=
  A.x * (B.y * C.z - C.y * B.z) + A.y * (B.z * C.x - C.z * B.x) +
    A.z * (B.x * C.y - C.x * B.y)

@[expose] public def sqNorm (A : Point) := A.x ^ 2 + A.y ^ 2

/-- Expand the circle determinant along its first column and clear denominators. -/
@[expose] public def cyclic (A B C X : Point) :=
  sqNorm A * B.z * C.z * X.z * det B C X - sqNorm B * A.z * C.z * X.z * det A C X +
    sqNorm C * A.z * B.z * X.z * det A B X - sqNorm X * A.z * B.z * C.z * det A B C = 0

@[expose] public def J (u v : ℝ) (X : Point) :=
  sqNorm X - u * X.x * X.z + v * X.z ^ 2

@[expose] public def K (v : ℝ) (X : Point) :=
  sqNorm X - (1 - v) * X.y * X.z - v * X.z ^ 2

/-- A circle through the feet E,F, the common points of J and K. -/
@[expose] public def onEF (u v θ : ℝ) (X : Point) :=
  J u v X + K v X + θ * (J u v X - K v X) = 0

/-- The two intersections of (AOR) with BC are (r,0), (d,0).
The points L and U are parametrized by their secants from A. -/
public structure Figure (u v r d t θ : ℝ) : Prop where
  proper : u ≠ 0 ∧ 1 + v ≠ 0
  distinct : d ≠ r
  onAQ : u * r = 2 * v
  onAOR : u ^ 2 + v ^ 2 - 1 - 2 * u * (r + d) + 2 * r * d * (1 - v) = 0
  second : d ≠ t
  onLH : det (H v) (Z u v d) (Z u v t) = 0
  throughO : onEF u v θ (O u v)

variable {u v r d t θ : ℝ}

lemma antipode (h : Figure u v r d t θ) : (M u v).z ≠ 0 ∧ onEF u v θ (M u v) := by
  have eq := h.throughO
  dsimp [onEF, J, K, O, sqNorm] at eq
  have p : θ * D u v = 2 * v * (1 + v) := by
    unfold D
    linear_combination -eq / 2
  obtain ⟨hu, hv'⟩ := h.proper
  have finite : D u v ≠ 0 := by
    by_cases zero : v = 0
    · intro bad
      have aq := h.onAQ
      rw [zero, mul_zero] at aq
      have r0 := (mul_eq_zero.mp aq).resolve_left hu
      have aor := h.onAOR
      unfold D at bad
      rw [zero, r0] at aor
      rw [zero] at bad
      apply h.distinct
      rw [r0]
      apply mul_left_cancel₀ (show 2 * u ≠ 0 by positivity)
      linear_combination bad - aor
    · exact (mul_ne_zero_iff.mp (p.trans_ne (by positivity))).2
  refine ⟨finite, ?_⟩
  dsimp [onEF, J, K, M, sqNorm]
  unfold D at p ⊢
  linear_combination (-u * (u * v * (1 + v)) + (1 - v) * v * (4 * v - u ^ 2) +
    2 * v * (u ^ 2 + v ^ 2 - 4 * v - 1)) * p

lemma secants (h : Figure u v r d t θ) :
    u * t * (u ^ 2 - v ^ 2 - 6 * v - 1) = 2 * v * (u ^ 2 - 4 * v) := by
  have hu := h.proper.1
  have e : 2 * v * (1 - v + u * (d + t)) = (1 + u ^ 2 - v ^ 2) * d * t := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr h.second)
    have line := h.onLH
    dsimp [det, H, Z] at line
    linear_combination line
  have f : u * D u v = 2 * (u ^ 2 - 2 * v + 2 * v ^ 2) * d := by
    unfold D
    linear_combination u * h.onAOR + (2 * u - 2 * d * (1 - v)) * h.onAQ
  apply mul_left_cancel₀ (show u ^ 2 + (v - 1) ^ 2 ≠ 0 by positivity)
  unfold D at f
  linear_combination -2 * (u ^ 2 - 2 * v + 2 * v ^ 2) * e +
    ((1 + u ^ 2 - v ^ 2) * t - 2 * v * u) * f

lemma onOW (h : Figure u v r d t θ) : det (W u v t) (O u v) (M u v) = 0 := by
  dsimp [det, W, O, M, D]
  linear_combination u * secants h

lemma onQTA (u v : ℝ) : cyclic (Q u v) (T u v) (A' u) (M u v) := by
  dsimp [cyclic, det, sqNorm, Q, T, A', M, D]
  ring

public theorem solution (h : Figure u v r d t θ) :
    ∃ X, X.z ≠ 0 ∧ det (W u v t) (O u v) X = 0 ∧ onEF u v θ X ∧
      cyclic (Q u v) (T u v) (A' u) X := by
  obtain ⟨finite, circle⟩ := antipode h
  exact ⟨M u v, finite, onOW h, circle, onQTA u v⟩

end Bariz.Turkey.Revenge2025.P6
