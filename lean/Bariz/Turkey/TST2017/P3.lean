module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2017, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1413812p7958101)

## Restatement

Let $D,E,F$ be the midpoints of $BC,CA,AB$ in triangle $ABC$. The incircle
touches $BC$ at $G$ and $AB$ at $I$. Let $J$ be the midpoint of $AD$ and let
$K=BJ\cap AG$. Choose $X$ on ray $CB$ such that $CX=CA$. The parallel to
$BC$ through $K$ meets $AX$ at $U$.

Suppose that $IU$ meets $BC$ at a point $P\ne G$. The tangent from $P$ to
the incircle other than $BC$ touches it at $Y$. Prove that $Y$ lies on the
circumcircle of $DEF$.

## Solution

Write $AI=x$, $BG=y$, $CG=z$, $a=y+z$, $s=x+a$ and $u=y-z$. Take $G$
as the origin and $B=(-y,0)$, $C=(z,0)$, $A=(h,k)$ with $k>0$. Let $r$ be
the inradius. Subtracting the squares of $AB=x+y$ and $AC=x+z$, then
using the area formula and Heron's formula, we get
$$
ah=xu,\qquad ak=2sr,\qquad sr^2=xyz.
$$

Write $K=tA$. Since $D=(-u/2,0)$ and $K=B+2t(J-B)$, we have
$t(a+2y)=2y$. Now $X=(-x,0)$, and therefore
$$
U=(th-(1-t)x,tk),\qquad I=\frac{y}{x+y}(h-x,k).
$$
Putting $P=(p,0)$, collinearity of $I,U,P$ gives
$$
t(y(h-x)-p(x+y))=y(th-(1-t)x-p).
$$
Multiplying by $a+2y$ and substituting for $t(a+2y)$ yields
$(a-2x)p=xu$.

The equation of $PY$ is
$$
L(v,w)=2rp(v-p)+(p^2-r^2)w=0.
$$
Indeed, this line passes through $P$, differs from $BC$ and has distance
$r$ from the incenter $(0,r)$, since $(2rp)^2+(p^2-r^2)^2=(p^2+r^2)^2$.

Consider the circle
$$
Q(v,w)=4axr(v^2+w^2-2rw)+(a-2x)^2L(v,w)=0.
$$
It contains $Y$ since both terms vanish there. On the horizontal axis,
using $(a-2x)p=xu$ gives $Q(v,0)=4axr(v+u/2)(v-h)$, so $D$ lies on it.
For the midpoint $M$ of $A$ and $(q,0)$, substituting the same identities gives
$$
\begin{aligned}
aQ(M)&=ra^2\bigl(xq^2+xuq-sr^2\bigr)\\
&=ra^2x(q+y)(q-z).
\end{aligned}
$$
Taking $q=z$ and $q=-y$ gives $E$ and $F$, proving the claim. $\square$
-/

namespace Bariz.Turkey.TST2017.P3

/-- Coordinates as in the solution. The last three fields put Y=(v,w) on
the incircle, with PY perpendicular to the radius and Y different from G. -/
public structure Figure (x y z h k r t p v w : ℝ) : Prop where
  hx : 0 < x
  hy : 0 < y
  hz : 0 < z
  hk : 0 < k
  hr : 0 < r
  ab : (h + y) ^ 2 + k ^ 2 = (x + y) ^ 2
  ac : (h - z) ^ 2 + k ^ 2 = (x + z) ^ 2
  area : (y + z) * k = 2 * (x + (y + z)) * r
  bj : t * (y + z + 2 * y) = 2 * y
  iu : t * (y * (h - x) - p * (x + y)) = y * (t * h - (1 - t) * x - p)
  outside : p ≠ 0
  circle : v ^ 2 + (w - r) ^ 2 = r ^ 2
  tangent : (v - p) * v + w * (w - r) = 0
  second : v ≠ 0 ∨ w ≠ 0

variable {x y z h k r t p v w : ℝ}

private lemma projection (f : Figure x y z h k r t p v w) :
    (y + z) * h = x * (y - z) := by
  linear_combination (f.ab - f.ac) / 2

private lemma radius (f : Figure x y z h k r t p v w) :
    (x + (y + z)) * r ^ 2 = x * y * z := by
  let a := y + z
  let s := x + a
  have hs : 0 < s := add_pos f.hx (add_pos f.hy f.hz)
  apply mul_left_cancel₀ (show 4 * s ≠ 0 by positivity)
  dsimp [s, a]
  linear_combination (y + z) ^ 2 * f.ab -
    ((y + z) * (h + y) + x * (y - z) + (y + z) * y) * projection f -
    ((y + z) * k + 2 * (x + (y + z)) * r) * f.area

private lemma intercept (f : Figure x y z h k r t p v w) :
    (y + z - 2 * x) * p = x * (y - z) := by
  apply mul_left_cancel₀ f.hy.ne'
  linear_combination (y + z + 2 * y) * f.iu + (p * (x + y) + 2 * x * y) * f.bj

private lemma second_tangent (f : Figure x y z h k r t p v w) :
    2 * r * p * (v - p) + (p ^ 2 - r ^ 2) * w = 0 := by
  have rel : p * v - r * w = 0 := by linear_combination f.circle - f.tangent
  have hw : w ≠ 0 := by
    intro he
    rw [he, mul_zero, sub_zero] at rel
    have hv : v = 0 := (mul_eq_zero.mp rel).resolve_left f.outside
    exact f.second.elim (fun hn => hn hv) (fun hn => hn he)
  apply mul_left_cancel₀ hw
  linear_combination p ^ 2 * f.circle - (p * v - r * w) * rel

/-- The expression Q with p eliminated. -/
private noncomputable def Q (a x u r v w : ℝ) : ℝ :=
  4 * a * x * r * (v ^ 2 + w ^ 2 - 2 * r * w) +
    2 * r * (a - 2 * x) * x * u * v - 2 * r * x ^ 2 * u ^ 2 +
    (x ^ 2 * u ^ 2 - (a - 2 * x) ^ 2 * r ^ 2) * w

private lemma contact (f : Figure x y z h k r t p v w) :
    Q (y + z) x (y - z) r v w = 0 := by
  unfold Q
  linear_combination 4 * (y + z) * x * r * f.circle +
    (y + z - 2 * x) ^ 2 * second_tangent f +
    ((2 * r - w) * ((y + z - 2 * x) * p + x * (y - z)) -
      2 * r * (y + z - 2 * x) * v) * intercept f

private lemma midpoint {a u q : ℝ} (ha : 0 < a)
    (hh : a * h = x * u) (hk : a * k = 2 * (x + a) * r)
    (hq : x * (q ^ 2 + u * q) = (x + a) * r ^ 2) :
    Q a x u r ((h + q) / 2) (k / 2) = 0 := by
  apply mul_left_cancel₀ ha.ne'
  unfold Q
  linear_combination
    (x * r * (a * (h + q) + x * u + a * q) + r * (a - 2 * x) * x * u) * hh +
    (x * r * (a * k + 2 * (x + a) * r - 4 * a * r) +
      (x ^ 2 * u ^ 2 - (a - 2 * x) ^ 2 * r ^ 2) / 2) * hk + r * a ^ 2 * hq

/-- A circle in Cartesian coordinates, allowing a common positive scale. -/
@[expose] public def OnCircle (a b c d X Y : ℝ) : Prop :=
  a * (X ^ 2 + Y ^ 2) + b * X + c * Y + d = 0

public theorem solution {x y z h k r t p v w : ℝ} (f : Figure x y z h k r t p v w) :
    ∃ a b c d : ℝ, 0 < a ∧
      OnCircle a b c d ((z - y) / 2) 0 ∧
      OnCircle a b c d ((h + z) / 2) (k / 2) ∧
      OnCircle a b c d ((h - y) / 2) (k / 2) ∧
      OnCircle a b c d v w := by
  let a := y + z
  let u := y - z
  have ha : 0 < a := add_pos f.hy f.hz
  have hx := f.hx
  have hr := f.hr
  let b := 2 * r * (a - 2 * x) * x * u
  let c := x ^ 2 * u ^ 2 - (a - 2 * x) ^ 2 * r ^ 2 - 8 * a * x * r ^ 2
  let d := -2 * r * x ^ 2 * u ^ 2
  have on (X Y : ℝ) (hQ : Q a x u r X Y = 0) : OnCircle (4 * a * x * r) b c d X Y := by
    unfold OnCircle
    unfold Q at hQ
    dsimp [b, c, d]
    linear_combination hQ
  refine ⟨_, b, c, d, by positivity, on _ _ ?_, on _ _ ?_, on _ _ ?_, on _ _ (contact f)⟩
  · dsimp [Q, a, u]
    ring
  · exact midpoint ha (projection f) f.area (by linear_combination -radius f)
  · rw [sub_eq_add_neg]
    exact midpoint ha (projection f) f.area (by linear_combination -radius f)

end Bariz.Turkey.TST2017.P3
