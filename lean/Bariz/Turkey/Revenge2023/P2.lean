module

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey Olympic Revenge 2023, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3027078p27225700)

## Restatement

Let $D$ lie on line $BC$ of triangle $ABC$. Take $E$ on $AC$ and $F$ on
$AB$ such that $DE\parallel AB$ and $DF\parallel AC$. The circles $(AEF)$
and $(ABC)$ meet again at $G$. Let $I$ be the second intersection of
$(DEF)$ with $BC$. Let $H$ and $O$ be the orthocenter and circumcenter
of triangle $DEF$. Assuming $G\ne H$, prove that $A,O,I$ are collinear
if and only if $G,H,I$ are collinear.

Proposed by Kaan Bilge

## Solution

We assume that $G$ and $H$ are distinct so that the line $GH$ is defined.
Take $A$ as origin and $\overrightarrow{AB},\overrightarrow{AC}$ as basis.
Write $u=AB^2$, $v=AC^2$ and $w=\overrightarrow{AB}\cdot\overrightarrow{AC}$.
For a point $X=(x,y)$ write $U_X=ux+wy$, $V_X=wx+vy$. These are its
scalar products with the basis vectors.

Let $D=(s,t)$, where $s+t=1$. Then $E=(0,t)$, $F=(s,0)$ and
$I=(s+k,t-k)$ for some $k\ne0$. The altitudes from $E,F$ and the
perpendicular bisectors of $DE,DF$ give
$$
(U_H,V_H)=(su,tv),\qquad (2U_O,2V_O)=(su+2tw,tv+2sw).
$$
Substituting $I$ in $OI^2=OD^2$ and canceling $k$ gives
$$
k(u+v-2w)=tv-su.
$$

The circles $(AEF)$ and $(ABC)$ have equations
$xU_X+yV_X=sux+tvy$ and $xU_X+yV_X=ux+vy$, respectively.
Thus $AG$ has direction $(sv,-tu)$. Moreover, the first equation gives
$\overrightarrow{AG}\cdot\overrightarrow{HG}=0$. Hence $I$ lies on $GH$
if and only if
$$
sv(U_I-su)-tu(V_I-tv)=0.
$$
Expanding the left side and using $s+t=1$ and $k(u+v-2w)=tv-su$ gives
$$
kuv+wst(v-u)-kw(sv+tu)=2V_OU_I-2U_OV_I.
$$
This is zero precisely when $A,O,I$ are collinear, since the linear map
$X\mapsto(U_X,V_X)$ has determinant $uv-w^2>0$. $\square$

The distinction between $G$ and $H$ matters. For example, if
$u=v=1$, $w=4/5$ and $D=(2/3,1/3)$, we get $G=H=(10/9,-5/9)$,
$I=(-1/6,7/6)$ and $O=(1/9,11/18)$. Here $A,O,I$ are not collinear.
-/

namespace Bariz.Turkey.Revenge2023.P2

@[ext] public structure Point where
  x : ℝ
  y : ℝ

@[expose] public def A : Point := ⟨0, 0⟩

@[expose] public def line (X Y Z : Point) : Prop :=
  (Y.x - X.x) * (Z.y - X.y) = (Y.y - X.y) * (Z.x - X.x)

@[expose] public def U (u w : ℝ) (X : Point) := u * X.x + w * X.y
@[expose] public def V (v w : ℝ) (X : Point) := w * X.x + v * X.y

@[expose] public def normSq (u v w : ℝ) (X : Point) :=
  X.x * U u w X + X.y * V v w X

/-- Use the basis AB, AC. The points F and E are (s,0) and (0,t).
The two equations for O are the perpendicular bisectors of DE and DF. -/
public structure Figure (u v w s t k : ℝ) (G H O : Point) : Prop where
  metric : 0 < u ∧ 0 < v ∧ 0 < u * v - w ^ 2
  base : s + t = 1
  proper : s ≠ 0 ∧ t ≠ 0
  altitudes : U u w H = s * u ∧ V v w H = t * v
  bisectors : 2 * U u w O = s * u + 2 * t * w ∧ 2 * V v w O = t * v + 2 * s * w
  first : normSq u v w G = s * u * G.x + t * v * G.y
  second : normSq u v w G = u * G.x + v * G.y
  other : G ≠ A
  chord : k ≠ 0 ∧
    normSq u v w ⟨s + k - O.x, t - k - O.y⟩ = normSq u v w ⟨s - O.x, t - O.y⟩

variable {u v w s t k : ℝ} {G H O I : Point}

lemma chord_eq (h : Figure u v w s t k G H O) :
    k * (u + v - 2 * w) = t * v - s * u := by
  obtain ⟨uO, vO⟩ := h.bisectors
  obtain ⟨ne, eq⟩ := h.chord
  apply mul_left_cancel₀ ne
  unfold normSq U V at eq
  unfold U at uO
  unfold V at vO
  linear_combination eq + k * uO - k * vO

lemma radical_axis (h : Figure u v w s t k G H O) :
    t * u * G.x + s * v * G.y = 0 ∧ G.x ≠ 0 := by
  have ax : t * u * G.x + s * v * G.y = 0 := by
    linear_combination h.first - h.second + (u * G.x + v * G.y) * h.base
  refine ⟨ax, fun e => h.other (Point.ext e ?_)⟩
  rw [e, mul_zero, zero_add] at ax
  exact (mul_eq_zero.mp ax).resolve_left (mul_ne_zero h.proper.1 h.metric.2.1.ne')

/-- Line GH is perpendicular to AG. -/
lemma perpendicular (h : Figure u v w s t k G H O) (ne : G ≠ H) :
    line G H I ↔ G.x * (U u w I - s * u) + G.y * (V v w I - t * v) = 0 := by
  let a := U u w G
  let b := V v w G
  have perp : a * (H.x - G.x) + b * (H.y - G.y) = 0 := by
    have e := h.first
    obtain ⟨hx, hy⟩ := h.altitudes
    unfold normSq U V at e
    unfold U at hx
    unfold V at hy
    unfold a b U V
    linear_combination -e + G.x * hx + G.y * hy
  have nz : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! bad
    apply (radical_axis h).2
    apply mul_left_cancel₀ h.metric.2.2.ne'
    obtain ⟨ha, hb⟩ := bad
    unfold a U at ha
    unfold b V at hb
    linear_combination v * ha - w * hb
  have eq : G.x * (U u w I - s * u) + G.y * (V v w I - t * v) =
      a * (I.x - G.x) + b * (I.y - G.y) := by
    have e := h.first
    unfold normSq U V at e
    unfold a b U V
    linear_combination e
  rw [eq]
  unfold line
  constructor
  · intro l
    by_cases dx : H.x = G.x
    · have dy : H.y ≠ G.y := fun e => ne (Point.ext dx e).symm
      apply mul_left_cancel₀ (sub_ne_zero.mpr dy)
      linear_combination (I.y - G.y) * perp - a * l
    · apply mul_left_cancel₀ (sub_ne_zero.mpr dx)
      linear_combination (I.x - G.x) * perp + b * l
  · intro e
    rcases nz with na | nb
    · apply mul_left_cancel₀ na
      linear_combination (I.y - G.y) * perp - (H.y - G.y) * e
    · apply mul_left_cancel₀ nb
      linear_combination (H.x - G.x) * e - (I.x - G.x) * perp

lemma determinant (h : Figure u v w s t k G H O) :
    let P : Point := ⟨s + k, t - k⟩
    s * v * (U u w P - s * u) - t * u * (V v w P - t * v) =
      2 * (u * v - w ^ 2) * (O.y * P.x - O.x * P.y) := by
  obtain ⟨uO, vO⟩ := h.bisectors
  have chord := chord_eq h
  obtain rfl : t = 1 - s := by linarith [h.base]
  unfold U at uO
  unfold V at vO
  dsimp [U, V]
  linear_combination -(w * (1 - s - k) + u * (s + k)) * vO +
    (v * (1 - s - k) + w * (s + k)) * uO - w * chord

lemma regular (h : Figure u v w s t k G H O) (ne : G ≠ H) :
    line A O ⟨s + k, t - k⟩ ↔ line G H ⟨s + k, t - k⟩ := by
  rw [perpendicular h ne]
  obtain ⟨ax, gx⟩ := radical_axis h
  have eq := determinant h
  let P : Point := ⟨s + k, t - k⟩
  have scale : s * v * (G.x * (U u w P - s * u) + G.y * (V v w P - t * v)) =
      (G.x * 2 * (u * v - w ^ 2)) * (O.y * P.x - O.x * P.y) := by
    linear_combination G.x * eq + (V v w P - t * v) * ax
  have pos := mul_ne_zero (mul_ne_zero gx (by norm_num : (2 : ℝ) ≠ 0)) h.metric.2.2.ne'
  rw [← mul_eq_zero_iff_left (mul_ne_zero h.proper.1 h.metric.2.1.ne'), scale,
    mul_eq_zero_iff_left pos, sub_eq_zero]
  simp [line, A, P, eq_comm]

public theorem collinear_iff (h : Figure u v w s t k G H O) :
    line G H ⟨s + k, t - k⟩ ↔ G = H ∨ line A O ⟨s + k, t - k⟩ := by
  by_cases eq : G = H
  · simp [line, eq]
  · rw [← regular h eq, or_iff_right eq]

public theorem solution (h : Figure u v w s t k G H O) (ne : G ≠ H) :
    line A O ⟨s + k, t - k⟩ ↔ line G H ⟨s + k, t - k⟩ := by
  rw [collinear_iff h, or_iff_right ne]

end Bariz.Turkey.Revenge2023.P2
