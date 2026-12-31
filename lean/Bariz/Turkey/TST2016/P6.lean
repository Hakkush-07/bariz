module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2016, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1225646p6159644)

## Restatement

Let $ABC$ be an isosceles triangle with $AB=AC$, and let $D$ be the midpoint of $BC$.
A line through $D$ meets rays $AB$ and $AC$ at $K$ and $L$, respectively. Let $E$ be
a point of $BC$ different from $D$. Choose $P$ on ray $AE$ beyond $E$ so that
$$
\angle KPL=90^\circ-\tfrac12\angle KAL.
$$
Lines $PK$ and $PL$ meet $(PDE)$ again at $X$ and $Y$, respectively.
Let $M=DX\cap AB$ and $N=DY\cap AC$. Prove that $P,M,A,N$ are concyclic.

## Solution

Take $D=(0,0)$, $B=(-1,0)$, $C=(1,0)$ and $A=(0,a)$. To simplify the
calculations write $[x,y]$ for the point $(x,ay)$, so squared lengths in
these coordinates are $x^2+a^2y^2$. Put
$$
P=[p,-q],\quad u=1+q,\quad E=[p/u,0],\quad
S=1+a^2,\quad T=AP^2=p^2+a^2u^2.
$$
We have $q>0$ and $|p|\le u$. Write the line $KL$ as $y=hx$ in the scaled
coordinates, where $|h|<1$. Then
$$
K=\frac{[-1,-h]}{1-h},\qquad L=\frac{[1,h]}{1+h}.
$$
Direction vectors of $PK,PL$ are
$$
[k,l]=[-1-(1-h)p,q-hu],\qquad [k',l']=[1-(1+h)p,q+hu].
$$
Since $\tan\angle KPL=a$, we have
$$
kk'+a^2ll'=|kl'-lk'|=2|q+hp|.
$$
If $q+hp<0$, then $1-hp>u\ge|p|$ and $|hu|\ge|hp|>q$.
Thus $kk'=p^2-(1-hp)^2$ and $ll'=q^2-h^2u^2$ are both negative,
which is impossible. Expanding with the positive sign gives
$$
(1-h^2)T=S(2u-1).
$$

Write $M=[s-1,s]$ and $N=[1-t,t]$. We claim that, with $V=Su-T$,
$$
s(V+hT)=u+p,\qquad t(V-hT)=u-p.
$$
Indeed the equation of $(PDE)$ is
$$
u(x^2+a^2y^2)-px+(p^2+a^2qu)y=0.
$$
At $X=[x,y]$ this can be rewritten as
$$
(x-p)(ux-py)+(y+q)(px+a^2uy)=0.
$$
Since $[x-p,y+q]$ is proportional to $[k,l]$ and $[x,y]$ is proportional
to $[s-1,s]$, we get
$$
k(u(s-1)-ps)+l(p(s-1)+a^2us)=0.
$$
This is the first identity, and the second follows similarly at $Y$.

Now
$$
V^2-h^2T^2=S^2u^2-2SuT+(1-h^2)T^2=S(u^2-p^2).
$$
Neither $V+hT$ nor $V-hT$ vanishes, since a zero would force $p=\mp u$
and $q+hp=0$, making $PK$ and $PL$ collinear. Therefore
$$
S\big((u-p)s+(u+p)t\big)=2V.
$$
Equivalently,
$$
T=\frac S2\big((u-p)(1-s)+(u+p)(1-t)\big).
$$
This is exactly the equation at $P$ of the circle through $A,M,N$.
Indeed, with origin $A$ and basis $[-1,-1],[1,-1]$, the equation is
$|Z-A|^2=S((1-s)\lambda+(1-t)\mu)$, where $\lambda,\mu$ are the
coordinates of $\overrightarrow{AZ}$. At $P$ they are $(u-p)/2,(u+p)/2$.
$\square$
-/

namespace Bariz.Turkey.TST2016.P6

/-- Incidences of a second intersection with the circle through P,D,E.
The vector (k,l) gives the line direction from P. The line from D passes
through (m,n), and the intersection is a nonzero multiple of this point. -/
@[expose] public def Contact (a p q k l m n : ℝ) : Prop :=
  ∃ x y b r : ℝ, b ≠ 0 ∧ x = b * m ∧ y = b * n ∧ k = r * (x - p) ∧ l = r * (y + q) ∧
    (1 + q) * (x ^ 2 + a ^ 2 * y ^ 2) - p * x + (p ^ 2 + a ^ 2 * q * (1 + q)) * y = 0

/-- A circle through A in scaled coordinates. -/
@[expose] public def OnCircle (a c d x y : ℝ) : Prop :=
  x ^ 2 + a ^ 2 * (y - 1) ^ 2 = c * x + d * (y - 1)

public structure Figure (a p q h s t : ℝ) : Prop where
  height : 0 < a
  beyond : 0 < q
  side : |p| ≤ 1 + q
  noncollinear : q + h * p ≠ 0
  angle : (-1 - (1 - h) * p) * (1 - (1 + h) * p) +
    a ^ 2 * ((q - h * (1 + q)) * (q + h * (1 + q))) = 2 * |q + h * p|
  first : Contact a p q (-1 - (1 - h) * p) (q - h * (1 + q)) (s - 1) s
  second : Contact a p q (1 - (1 + h) * p) (q + h * (1 + q)) (1 - t) t

variable {a p q h s t : ℝ}

private lemma projection {k l m n : ℝ} (f : Contact a p q k l m n) :
    k * ((1 + q) * m - p * n) + l * (p * m + a ^ 2 * (1 + q) * n) = 0 := by
  obtain ⟨x, y, b, r, ne, hx, hy, hk, hl, eq⟩ := f
  subst x y k l
  apply mul_left_cancel₀ ne
  linear_combination r * eq

private lemma orientation (f : Figure a p q h s t) : 0 < q + h * p := by
  by_contra! hn
  have lt := lt_of_le_of_ne hn f.noncollinear
  have a₁ : p ^ 2 ≤ (1 + q) ^ 2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg p) f.side 2
  have xx : (-1 - (1 - h) * p) * (1 - (1 + h) * p) < 0 := by
    nlinarith [mul_pos (show 0 < 1 - h * p - (1 + q) by linarith)
      (show 0 < 1 - h * p + (1 + q) by linarith [f.beyond])]
  have yy : (q - h * (1 + q)) * (q + h * (1 + q)) < 0 := by
    nlinarith [mul_le_mul_of_nonneg_left a₁ (sq_nonneg h),
      mul_pos (show 0 < -h * p - q by linarith) (show 0 < -h * p + q by linarith [f.beyond])]
  have angle := f.angle
  have term := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) yy.le
  linarith [abs_nonneg (q + h * p)]

private lemma relation (f : Figure a p q h s t) :
    (1 - h ^ 2) * (p ^ 2 + a ^ 2 * (1 + q) ^ 2) = (1 + a ^ 2) * (2 * (1 + q) - 1) := by
  have angle := f.angle
  rw [abs_of_pos (orientation f)] at angle
  linear_combination angle

private noncomputable def S (a : ℝ) := 1 + a ^ 2
private noncomputable def T (a p q : ℝ) := p ^ 2 + a ^ 2 * (1 + q) ^ 2
private noncomputable def V (a p q : ℝ) := S a * (1 + q) - T a p q

private lemma intersections (f : Figure a p q h s t) :
    s * (V a p q + h * T a p q) = 1 + q + p ∧
    t * (V a p q - h * T a p q) = 1 + q - p := by
  unfold V S T
  constructor
  · linear_combination -projection f.first
  · linear_combination -projection f.second

private lemma nonzero (f : Figure a p q h s t) :
    V a p q + h * T a p q ≠ 0 ∧ V a p q - h * T a p q ≠ 0 := by
  have pos : 0 < S a * (1 + q) := by
    have := f.beyond
    unfold S
    positivity
  obtain ⟨u, v⟩ := intersections f
  constructor
  · intro e
    rw [e, mul_zero] at u
    have hp : p = -(1 + q) := by linarith
    have zero := f.noncollinear
    rw [hp] at zero e
    apply zero
    apply mul_left_cancel₀ pos.ne'
    unfold V T S at *
    linear_combination -e
  · intro e
    rw [e, mul_zero] at v
    have hp : p = 1 + q := by linarith
    have zero := f.noncollinear
    rw [hp] at zero e
    apply zero
    apply mul_left_cancel₀ pos.ne'
    unfold V T S at *
    linear_combination -e

private lemma product (f : Figure a p q h s t) :
    (V a p q + h * T a p q) * (V a p q - h * T a p q) =
      S a * ((1 + q) ^ 2 - p ^ 2) := by
  unfold V S T
  linear_combination (p ^ 2 + a ^ 2 * (1 + q) ^ 2) * relation f

private lemma reciprocal (f : Figure a p q h s t) : s * t * S a = 1 := by
  obtain ⟨u, v⟩ := intersections f
  obtain ⟨l, r⟩ := nonzero f
  apply mul_right_cancel₀ (mul_ne_zero l r)
  linear_combination
    t * (V a p q - h * T a p q) * S a * u + (1 + q + p) * S a * v - product f

private lemma finish (f : Figure a p q h s t) :
    S a * ((1 + q - p) * s + (1 + q + p) * t) = 2 * V a p q := by
  obtain ⟨u, v⟩ := intersections f
  linear_combination
    2 * V a p q * reciprocal f - S a * t * u - S a * s * v

public theorem solution (f : Figure a p q h s t) :
    ∃ c d : ℝ, OnCircle a c d 0 1 ∧ OnCircle a c d (s - 1) s ∧
      OnCircle a c d (1 - t) t ∧ OnCircle a c d p (-q) := by
  refine ⟨(1 + a ^ 2) * (s - t) / 2, (1 + a ^ 2) * (s + t - 2) / 2,
    ?_, ?_, ?_, ?_⟩
  · unfold OnCircle
    ring
  · unfold OnCircle
    ring
  · unfold OnCircle
    ring
  · have h := finish f
    unfold V T S at h
    unfold OnCircle
    linear_combination h / 2

end Bariz.Turkey.TST2016.P6
