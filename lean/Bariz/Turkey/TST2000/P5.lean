module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2000, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h396243p2203320)

## Restatement

Points $M,N,K,L$ lie in the interiors of sides $AB,BC,CD,DA$ of a rhombus
$ABCD$, respectively. The lines $MN,KL$ are parallel and their
distance equals the height of the rhombus. Prove that the circumcircles
of $ALM$ and $NCK$ have a common point, while those of $LDK$ and
$MBN$ are disjoint.

## Solution

Take unit side length, put $p=BD^2$, $q=4-p=AC^2$ and use
$\overrightarrow{AB},\overrightarrow{AD}$ as oblique axes at $A$.
Since $MN\parallel LK$, we can write
$$
BM=tx,\quad BN=ty,\quad DK=(1-t)x,\quad DL=(1-t)y
$$
with $x,y>0$ and $0<t<1$. Define
$H(a,b)=(a-b)^2+pab$ and $h=x+y-xy$. The lines have equations
$yX-xY=y(1-tx)$ and $yX-xY=-x(1-(1-t)y)$. Their distance is
$h\sin A/\sqrt{H(x,-y)}$, since the direction $(x,y)$ has length
$\sqrt{H(x,-y)}$. Thus $h>0$ and
$$
h^2=H(x,-y)=(x+y)^2-pxy,\qquad p=x+y+h.
$$

For any vector whose dot products with the axes are $a/2,b/2$,
its squared length multiplied by $4\sin^2 A$ equals $H(a,b)$.
Use this common scale for all squared lengths below. The center of
each corner circle projects onto the two incident sides at the
midpoints of the two segments cut off there.

For the circles at $B,D$ the squared radii are $t^2h^2,(1-t)^2h^2$.
The squared distance between their centers is
$$
H(p-x,y-p)=h^2+pqh>h^2,
$$
so they are disjoint.

For the circles at $A,C$ the squared radii $R,S$ and squared
center distance $d$ are
$$
R=H(1-tx,1-(1-t)y),\quad S=H(1-(1-t)x,1-ty),\quad
d=H(2-p+x,2-p+y).
$$
Put $s=1-2t$. Expanding and using $x+y=p-h$, $xy=p-2h$ gives
$$
\begin{aligned}
R-S&=s(x-y)h,& 2(R+S)-d&=pqh+s^2h^2,\\
d-(x-y)^2&=pq(1-h),& d&=h((p-3)^2+h-1).
\end{aligned}
$$
The two circles have a common point exactly when
$\Delta=d(2(R+S)-d)-(R-S)^2\ge0$. Indeed, for $d>0$ this
expression is $4d$ times the squared height of the intersection
above the line of centers, and for $d=0$ the condition is $R=S$.

Substitution gives $\Delta=pqh(d+s^2h(1-h))$. If $h\le1$ the
last factor is clearly nonnegative. If $h>1$ it equals
$h((p-3)^2+4t(1-t)(h-1))\ge0$. This proves both assertions.
$\square$
-/

namespace Bariz.Turkey.TST2000.P5

open Real

@[expose] public noncomputable def H (p a b : ℝ) := (a - b) ^ 2 + p * a * b

/-- The centers in these rescaled coordinates are (0,0) and (√d,0). -/
@[expose] public def meet (d R S : ℝ) :=
  ∃ u v : ℝ, u ^ 2 + v ^ 2 = R ∧ (u - √d) ^ 2 + v ^ 2 = S

private noncomputable def disc (d R S : ℝ) := d * (2 * (R + S) - d) - (R - S) ^ 2

private lemma length_sq {p : ℝ} (hp : 0 < p) (hq : 0 < 4 - p) (a b : ℝ) :
    0 ≤ H p a b := by
  unfold H
  linarith only [mul_nonneg hp.le (sq_nonneg (a + b)),
    mul_nonneg hq.le (sq_nonneg (a - b))]

private lemma height {d R S u : ℝ} (hd : 0 ≤ d) (hu : 2 * √d * u = d + R - S) :
    disc d R S = 4 * d * (R - u ^ 2) := by
  unfold disc
  linear_combination (2 * √d * u + d + R - S) * hu - 4 * u ^ 2 * sq_sqrt hd

private lemma criterion {d R S : ℝ} (hd : 0 ≤ d) (hr : 0 ≤ R) :
    meet d R S ↔ 0 ≤ disc d R S := by
  constructor
  · rintro ⟨u, v, h, k⟩
    have hu : 2 * √d * u = d + R - S := by linear_combination h - k + sq_sqrt hd
    rw [height hd hu, ← h, add_sub_cancel_left]
    positivity
  · intro h
    rcases hd.eq_or_lt with z | pos
    · subst d
      unfold disc at h
      have e : S = R := by nlinarith
      exact ⟨√R, 0, by simp [sq_sqrt hr], by simp [sq_sqrt hr, e]⟩
    let u := (d + R - S) / (2 * √d)
    have hu : 2 * √d * u = d + R - S := mul_div_cancel₀ _ (by positivity)
    rw [height hd hu] at h
    have hv : 0 ≤ R - u ^ 2 := nonneg_of_mul_nonneg_right h (by positivity)
    refine ⟨u, √(R - u ^ 2), ?_, ?_⟩
    · rw [sq_sqrt hv]
      ring
    · rw [sq_sqrt hv]
      linear_combination sq_sqrt hd - hu

private lemma far {p x y h t : ℝ} (hp : 0 < p) (hq : 0 < 4 - p) (hh : 0 < h)
    (ht : 0 < t) (ht' : t < 1) (sum : p = x + y + h) (gap : H p x (-y) = h ^ 2) :
    ¬meet (H p (p - x) (y - p)) (t ^ 2 * h ^ 2) ((1 - t) ^ 2 * h ^ 2) := by
  let d := H p (p - x) (y - p)
  have dist : d = h ^ 2 + p * (4 - p) * h := by
    unfold d
    unfold H at *
    linear_combination gap + p * (4 - p) * sum
  have gt : h ^ 2 < d := by rw [dist]; exact lt_add_of_pos_right _ (by positivity)
  have gt' : (1 - 2 * t) ^ 2 * h ^ 2 < d := by
    linarith only [gt, show 0 < 4 * t * (1 - t) * h ^ 2 by
      have := sub_pos.mpr ht'
      positivity]
  rw [criterion (length_sq hp hq _ _) (by positivity)]
  apply not_le_of_gt
  calc
    _ = (h ^ 2 - d) * (d - (1 - 2 * t) ^ 2 * h ^ 2) := by unfold disc d; ring
    _ < 0 := mul_neg_of_neg_of_pos (sub_neg.mpr gt) (sub_pos.mpr gt')

private lemma near {p x y h t : ℝ} (hp : 0 < p) (hq : 0 < 4 - p) (hh : 0 < h)
    (ht : 0 < t) (ht' : t < 1) (sum : p = x + y + h) (prod : x * y = p - 2 * h)
    (gap : H p x (-y) = h ^ 2) :
    meet (H p (2 - p + x) (2 - p + y))
      (H p (1 - t * x) (1 - (1 - t) * y)) (H p (1 - (1 - t) * x) (1 - t * y)) := by
  let d := H p (2 - p + x) (2 - p + y)
  let R := H p (1 - t * x) (1 - (1 - t) * y)
  let S := H p (1 - (1 - t) * x) (1 - t * y)
  have diff : R - S = (1 - 2 * t) * (x - y) * h := by
    unfold R S H
    linear_combination (1 - 2 * t) * (x - y) * sum
  have add : 2 * (R + S) - d = p * (4 - p) * h + (1 - 2 * t) ^ 2 * h ^ 2 := by
    unfold R S d
    unfold H at *
    linear_combination p * (4 - p) * sum + (1 - 2 * t) ^ 2 * gap
  have ds : d - (x - y) ^ 2 = p * (4 - p) * (1 - h) := by
    unfold d H
    linear_combination p * prod - p * (2 - p) * sum
  have bound : 0 ≤ d + (1 - 2 * t) ^ 2 * h * (1 - h) := by
    rcases le_total h 1 with small | large
    · have := sub_nonneg.mpr small
      exact add_nonneg (length_sq hp hq _ _) (by positivity)
    have form : d = h * ((p - 3) ^ 2 + h - 1) := by
      linear_combination ds - (p - h + x + y) * sum - 4 * prod
    have eq : d + (1 - 2 * t) ^ 2 * h * (1 - h) =
        h * ((p - 3) ^ 2 + 4 * t * (1 - t) * (h - 1)) := by rw [form]; ring
    rw [eq]
    have := sub_pos.mpr ht'
    have := sub_nonneg.mpr large
    positivity
  rw [criterion (length_sq hp hq _ _) (length_sq hp hq _ _)]
  change 0 ≤ disc d R S
  unfold disc
  rw [add, diff]
  calc
    0 ≤ p * (4 - p) * h * (d + (1 - 2 * t) ^ 2 * h * (1 - h)) := by positivity
    _ = _ := by linear_combination -((1 - 2 * t) ^ 2 * h ^ 2) * ds

public theorem solution {p x y t : ℝ} (hp : 0 < p) (hq : 0 < 4 - p) (hx : 0 < x)
    (hy : 0 < y) (ht : 0 < t) (ht' : t < 1) (pos : 0 < x + y - x * y)
    (gap : H p x (-y) = (x + y - x * y) ^ 2) :
    meet (H p (2 - p + x) (2 - p + y))
      (H p (1 - t * x) (1 - (1 - t) * y)) (H p (1 - (1 - t) * x) (1 - t * y)) ∧
    ¬meet (H p (p - x) (y - p)) (t ^ 2 * (x + y - x * y) ^ 2)
      ((1 - t) ^ 2 * (x + y - x * y) ^ 2) := by
  have sum : p = x + y + (x + y - x * y) := by
    apply mul_left_cancel₀ (mul_pos hx hy).ne'
    unfold H at gap
    linear_combination -gap
  exact ⟨near hp hq pos ht ht' sum (by linarith) gap, far hp hq pos ht ht' sum gap⟩

end Bariz.Turkey.TST2000.P5
