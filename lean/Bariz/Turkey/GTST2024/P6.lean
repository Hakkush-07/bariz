module

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Turkey EGMO Team Selection Test 2024, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3254480p29882954)

## Restatement

Two circles $\omega_1,\omega_2$ intersect at $X,Y$. Their common tangents
$AC$ and $BD$ touch $\omega_1$ at $A,B$ and $\omega_2$ at $C,D$,
respectively. Reflect $Y$ across $AC$ to obtain $Z$. Let $BC$ meet
$\omega_1$ again at $K$ and $AD$ meet $\omega_2$ again at $L$.
Prove that the tangents to $\omega_1$ at $K$ and to $\omega_2$ at $L$
meet on $XZ$.

## Solution

We shall show that the common point is on $AC$ and divides it in the ratio
of the radii. Take $A=(0,0)$ and $C=(1,0)$. The centers are $(0,r)$ and
$(1,s)$ with $r,s>0$. Let $P=(r/(r+s),0)$.

Let $(u,v)$ be the inward unit normal to $BD$. Then
$B=(-ru,r(1-v))$ and $D=(1-su,s(1-v))$. Taking the scalar product of
$\overrightarrow{BD}$ with $(u,v)$ gives $u=(s-r)(1-v)$. Thus if $B=(b,h)$,
then $b=(r-s)h$.

Write $K=(x,y)=(1-t+tb,th)$, where $t\ne1$. Using $b^2+h^2=2rh$, we get
$$
0=x^2+y^2-2ry=(1-t)(x-(r+s)y).
$$
Hence $x=(r+s)y$. The tangent to $\omega_1$ at $K$ meets the horizontal
axis where $xX=ry$, so it passes through $P$. Interchanging the circles
gives the same result at $L$.

Finally, subtracting the circle equations shows that any common point is
of the form $(\tfrac12+(r-s)w,w)$. Substitution gives
$$
4((r-s)^2+1)w^2-4(r+s)w+1=0.
$$
Let $h,k$ be the ordinates of $X,Y$. By Vieta's formulas
$h+k=4(r+s)hk$. The line joining $X$ to $Z$ therefore cuts $AC$ at
$$
\frac{k(\tfrac12+(r-s)h)+h(\tfrac12+(r-s)k)}{h+k}
=\frac12+\frac{r-s}{2(r+s)}=\frac{r}{r+s}.
$$
Thus $P$ lies on $XZ$ as desired. $\square$
-/

namespace Bariz.Turkey.GTST2024.P6

public structure Point where
  x : ℝ
  y : ℝ

@[expose] public def A : Point := ⟨0, 0⟩
@[expose] public def C : Point := ⟨1, 0⟩
@[expose] public def reflect (Y : Point) : Point := ⟨Y.x, -Y.y⟩

@[expose] public def onLine (U V P : Point) :=
  (P.x - U.x) * (V.y - U.y) = (P.y - U.y) * (V.x - U.x)

/-- Circle with center (a,r) and radius r, tangent to the horizontal axis. -/
@[expose] public def onCircle (a r : ℝ) (X : Point) :=
  (X.x - a) ^ 2 + X.y ^ 2 = 2 * r * X.y

@[expose] public def onTangent (a r : ℝ) (X P : Point) :=
  (P.x - X.x) * (X.x - a) + (P.y - X.y) * (X.y - r) = 0

/-- The radii to B and D share the same unit normal, perpendicular to BD. -/
@[expose] public def commonTangent (r s : ℝ) (B D : Point) :=
  ∃ u v : ℝ, u ^ 2 + v ^ 2 = 1 ∧
    B = ⟨-r * u, r * (1 - v)⟩ ∧ D = ⟨1 - s * u, s * (1 - v)⟩ ∧
    u * (D.x - B.x) + v * (D.y - B.y) = 0

@[expose] public def secant (U V W : Point) :=
  W ≠ V ∧ ∃ t : ℝ, W.x = (1 - t) * U.x + t * V.x ∧ W.y = (1 - t) * U.y + t * V.y

variable {r s : ℝ} {B D K L X Y : Point}

lemma contact (h : commonTangent r s B D) :
    onCircle 0 r B ∧ B.x = (r - s) * B.y ∧
    onCircle 1 s D ∧ 1 - D.x = (s - r) * D.y := by
  obtain ⟨u, v, unit, rfl, rfl, normal⟩ := h
  have rel : u = (s - r) * (1 - v) := by
    linear_combination normal + (s - r) * unit
  unfold onCircle
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination r ^ 2 * unit
  · linear_combination -r * rel
  · linear_combination s ^ 2 * unit
  · linear_combination s * rel

/-- Substitute the secant in the circle equation and cancel the root at B. -/
lemma factor {b h x y t : ℝ}
    (circle : b ^ 2 + h ^ 2 = 2 * r * h) (slope : b = (r - s) * h)
    (second : x ^ 2 + y ^ 2 = 2 * r * y) (ne : t ≠ 1)
    (hx : x = 1 - t + t * b) (hy : y = t * h) : x = (r + s) * y := by
  subst x y
  apply mul_left_cancel₀ (sub_ne_zero.mpr ne.symm)
  linear_combination second - t ^ 2 * circle - t * (1 - t) * slope

lemma first_tangent (pos : 0 < r + s)
    (hb : onCircle 0 r B) (slope : B.x = (r - s) * B.y)
    (point : onCircle 0 r K) (line : secant C B K) :
    onTangent 0 r K ⟨r / (r + s), 0⟩ := by
  obtain ⟨ne, t, hx, hy⟩ := line
  simp only [C, mul_one, mul_zero, zero_add] at hx hy
  have nt : t ≠ 1 := by
    rintro rfl
    exact ne (by cases K; cases B; simp_all)
  simp only [onCircle, sub_zero] at hb point
  have eq := factor hb slope point nt hx hy
  simp only [onTangent, sub_zero]
  field_simp
  linear_combination r * eq - (r + s) * point

lemma second_tangent (pos : 0 < r + s)
    (hd : onCircle 1 s D) (slope : 1 - D.x = (s - r) * D.y)
    (point : onCircle 1 s L) (line : secant A D L) :
    onTangent 1 s L ⟨r / (r + s), 0⟩ := by
  obtain ⟨ne, t, hx, hy⟩ := line
  simp only [A, mul_zero, zero_add] at hx hy
  have nt : t ≠ 1 := by
    rintro rfl
    exact ne (by cases L; cases D; simp_all)
  unfold onCircle at hd point
  rw [← neg_sq, neg_sub] at hd point
  have eq := factor hd slope point nt (by rw [hx]; ring) hy
  unfold onTangent
  field_simp
  linear_combination s * eq - (r + s) * point

lemma radical (h : onCircle 0 r X ∧ onCircle 1 s X) :
    2 * X.x = 1 + 2 * (r - s) * X.y ∧
    4 * ((r - s) ^ 2 + 1) * X.y ^ 2 - 4 * (r + s) * X.y + 1 = 0 := by
  obtain ⟨h₁, h₂⟩ := h
  unfold onCircle at h₁ h₂
  have eq : 2 * X.x = 1 + 2 * (r - s) * X.y := by linear_combination h₁ - h₂
  refine ⟨eq, ?_⟩
  linear_combination 4 * h₁ - (2 * X.x + 1 + 2 * (r - s) * X.y) * eq

lemma reflected_chord (pos : 0 < r + s) (ne : X ≠ Y)
    (hX : onCircle 0 r X ∧ onCircle 1 s X)
    (hY : onCircle 0 r Y ∧ onCircle 1 s Y) :
    onLine X (reflect Y) ⟨r / (r + s), 0⟩ := by
  obtain ⟨x, hx⟩ := radical hX
  obtain ⟨y, hy⟩ := radical hY
  have diff : X.y ≠ Y.y := by
    intro eq
    rw [eq] at x
    have same : X.x = Y.x := by linarith
    exact ne (by cases X; cases Y; congr)
  have vieta : X.y + Y.y = 4 * (r + s) * X.y * Y.y := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr diff)
    linear_combination X.y ^ 2 * hy - Y.y ^ 2 * hx
  unfold onLine reflect
  field_simp
  apply mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)
  linear_combination (r + s) * Y.y * x + (r + s) * X.y * y + (s - r) * vieta

public theorem solution (hr : 0 < r) (hs : 0 < s) (ne : X ≠ Y)
    (hX : onCircle 0 r X ∧ onCircle 1 s X)
    (hY : onCircle 0 r Y ∧ onCircle 1 s Y)
    (hBD : commonTangent r s B D)
    (hK : onCircle 0 r K) (hBC : secant C B K)
    (hL : onCircle 1 s L) (hAD : secant A D L) :
    ∃ P, onTangent 0 r K P ∧ onTangent 1 s L P ∧ onLine X (reflect Y) P := by
  have pos := add_pos hr hs
  obtain ⟨hb, b, hd, d⟩ := contact hBD
  exact ⟨_, first_tangent pos hb b hK hBC, second_tangent pos hd d hL hAD,
    reflected_chord pos ne hX hY⟩

end Bariz.Turkey.GTST2024.P6
