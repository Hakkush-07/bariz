module

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey Mathematical Olympiad 2020, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2479384p20801903)

## Restatement

Let $P$ be an interior point of an acute triangle $ABC$, different from
the orthocenter. Let $D,E$ be the projections of $A$ onto $BP,CP$, and
$F,G$ the projections of $P$ onto $AB,AC$, respectively. Let $X$ be the
midpoint of $AP$. If the circles $(DFX)$ and $(EGX)$ meet again at a
point $T$ on $BC$, prove that $AP\perp BC$ or $\angle PBA=\angle PCA$.

## Solution

Notice that $(DFX)$ is the nine-point circle of $ABP$. The map
$Z\mapsto A+B+P-2Z$ takes this circle to $(ABP)$. Indeed, it sends
$X$ to $B$ and $D,F$ to the reflections of $A,P$ in the perpendicular
bisectors of $BP,BA$, respectively.

Take $T$ as origin and put $A=(u,v)$, $P=(x,y)$, $B=(b,0)$ and $C=(c,0)$,
where $0<y<v$ and $b<c$. Write $W=ux+vy$ and $\Delta=uy-vx$.
We claim that
$$
W\Delta=b^2(xy-uv)=c^2(xy-uv).
$$
Indeed, the circle $(ABP)$ has equation
$Q(X,Y)=X^2+Y^2-lX-mY=n$. It contains $A+B+P$ by the observation above.
Subtracting the equations for $A,B,P$ from that for $A+B+P$ gives
$n=-W-b(u+x)$. Thus
$$
b(l-u-x)=b^2+W,\qquad (l-u-x)\Delta=b(y-v)(u+x),
$$
the second equality following from $yQ(A)-vQ(P)=(y-v)n$.
Eliminating $l$ and repeating for $C$ proves the claim.

If $xy=uv$, then $W>0$ since $xy=uv$ gives $yW=v(u^2+y^2)$.
Hence $\Delta=0$, so $u(y^2-v^2)=0$ and $u=x=0$. Thus $AP\perp BC$.

Otherwise $c=-b$. Since both angles in question are acute,
it suffices to compare their tangents. They are
$$
\frac{c(v-y)-\Delta}{W+c(u+x)+c^2},\qquad
\frac{c(v-y)+\Delta}{W-c(u+x)+c^2},
$$
respectively. Cross multiplication gives exactly
$W\Delta=c^2(xy-uv)$, as desired. $\square$
-/

namespace Bariz.Turkey.MO2020.P2

open InnerProductGeometry
open scoped ComplexConjugate

@[expose] public noncomputable def dot (U V : ℂ) := U.re * V.re + U.im * V.im

/-- The level sets of Q are circles with center L/2. -/
@[expose] public noncomputable def Q (L U : ℂ) := dot U U - dot L U

@[expose] public def Foot (A B P D : ℂ) : Prop :=
  dot (A - D) (P - B) = 0 ∧ ∃ t : ℝ, D = B + t • (P - B)

/-- The origin lies on the circle through D,F and the midpoint of AP.
We also name the circle of ABP by twice its center. -/
@[expose] public def Side (A P B : ℂ) : Prop :=
  ∃ D F L : ℂ, Foot A B P D ∧ Foot P B A F ∧ Q L A = Q L B ∧ Q L P = Q L B ∧
    ∀ N : ℂ, Q N D = Q N ((A + P) / 2) → Q N F = Q N ((A + P) / 2) →
      Q N 0 = Q N ((A + P) / 2)

private lemma reflection {A P B D L : ℂ} (foot : Foot A B P D) (eq : Q L P = Q L B) :
    Q L (A + P + B - 2 * D) = Q L A := by
  obtain ⟨perp, t, rfl⟩ := foot
  simp [Q, dot, Complex.real_smul] at perp eq ⊢
  linear_combination (1 - 2 * t) * (eq + 2 * perp)

private lemma nine_point {A P B : ℂ} (h : Side A P B) :
    ∃ L : ℂ, Q L A = Q L B ∧ Q L P = Q L B ∧ Q L (A + P + B) = Q L B := by
  obtain ⟨D, F, L, d, f, a, p, through⟩ := h
  refine ⟨L, a, p, ?_⟩
  let S := A + P + B
  have transform (U : ℂ) :
      Q L (S - 2 * U) = Q L S + 4 * Q (S - L / 2) U := by
    simp [Q, dot]
    ring
  have transfer {U : ℂ} (hu : Q L (S - 2 * U) = Q L B) :
      Q (S - L / 2) U = Q (S - L / 2) ((A + P) / 2) := by
    have mid : S - 2 * ((A + P) / 2) = B := by unfold S; ring
    rw [transform] at hu
    have hm := transform ((A + P) / 2)
    rw [mid] at hm
    linarith
  have hd := (reflection d p).trans a
  have hf := (reflection f a).trans p
  rw [add_comm P A] at hf
  have origin := through _ (transfer hd) (transfer hf)
  have zero : Q L (S - 2 * 0) = Q L B := by
    rw [transform, origin, ← transform]
    congr 1
    unfold S
    ring
  simpa [S] using zero

variable {u v x y b c : ℝ}

private lemma identity (h : Side ⟨u, v⟩ ⟨x, y⟩ b) :
    (u * x + v * y) * (u * y - v * x) = b ^ 2 * (x * y - u * v) := by
  obtain ⟨⟨l, m⟩, a, p, s⟩ := nine_point h
  simp only [Q, dot, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im]
    at a p s
  have one : b * (l - u - x) = b ^ 2 + u * x + v * y := by
    linear_combination (a + p - s) / 2
  have two : (l - u - x) * (u * y - v * x) = b * (y - v) * (u + x) := by
    linear_combination v * p - y * a + (y - v) * one
  linear_combination b * two - (u * y - v * x) * one

private lemma rotate (P A : ℂ) :
    angle P A = angle (1 : ℂ) (conj P * A) := by
  rw [angle, angle, norm_mul, Complex.norm_conj]
  simp [Complex.inner]
  congr 2
  ring

/-- T is the origin, with B and C on the real axis. The positive dot
products express that PBA and PCA are acute. -/
public theorem solution (order : b < c) (hy : 0 < y) (hv : y < v)
    (left : 0 < (x - b) * (u - b) + y * v) (right : 0 < (x - c) * (u - c) + y * v)
    (bb : Side ⟨u, v⟩ ⟨x, y⟩ b) (cc : Side ⟨u, v⟩ ⟨x, y⟩ c) :
    u = x ∨ EuclideanGeometry.angle (⟨x, y⟩ : ℂ) b ⟨u, v⟩ =
      EuclideanGeometry.angle (⟨x, y⟩ : ℂ) c ⟨u, v⟩ := by
  have p := identity bb
  have q := identity cc
  by_cases h : x * y = u * v
  · left
    have vp := lt_trans hy hv
    have pos : 0 < u * x + v * y := by
      apply pos_of_mul_pos_right _ hy.le
      have e : y * (u * x + v * y) = v * (u ^ 2 + y ^ 2) := by linear_combination u * h
      rw [e]
      positivity
    rw [h, sub_self, mul_zero, mul_eq_zero_iff_left pos.ne'] at p
    have zero : u = 0 := by
      apply mul_right_cancel₀ (show y ^ 2 - v ^ 2 ≠ 0 by nlinarith)
      linear_combination y * p + v * h
    rw [zero, zero_mul, mul_eq_zero_iff_right hy.ne'] at h
    exact zero.trans h.symm
  · right
    have square := mul_right_cancel₀ (sub_ne_zero.mpr h) (p.symm.trans q)
    have opp : b = -c := (sq_eq_sq_iff_eq_or_eq_neg.mp square).resolve_left order.ne
    let A : ℂ := ⟨u, v⟩
    let P : ℂ := ⟨x, y⟩
    have similar : ((x - c) * (u - c) + y * v) • (conj (P - b) * (A - b)) =
        ((x - b) * (u - b) + y * v) • (conj (A - c) * (P - c)) := by
      rw [opp]
      apply Complex.ext <;> simp [A, P, Complex.real_smul]
      · ring
      · linear_combination -2 * q
    simp only [EuclideanGeometry.angle, vsub_eq_sub]
    rw [angle_comm ((⟨x, y⟩ : ℂ) - c), rotate, rotate ((⟨u, v⟩ : ℂ) - c),
      ← angle_smul_right_of_pos _ _ right, similar, angle_smul_right_of_pos _ _ left]

end Bariz.Turkey.MO2020.P2
