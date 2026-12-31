module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2016, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1225643p6159614)

## Restatement

Let $ABC$ be an acute triangle with $AB\ne AC$, and let $P$ be an interior
point on the altitude from $A$. Lines $BP,CP$ meet $AC,AB$ at $D,E$,
respectively. Tangents from $D,E$ to $(BPC)$ touch it at $K,L$, respectively,
inside $ABC$. Lines $DK,EL$ meet $(AKC),(ALB)$ again at $M,N$, respectively.
Prove that
$$
\frac{KD}{MD}=\frac{LE}{NE}
\quad\Longleftrightarrow\quad
P\text{ is the orthocenter of }ABC.
$$

## Solution

Write $u=AD\cdot AC$, $v=AE\cdot AB$ and let $w$ be the power of $A$
with respect to $(BPC)$. Since $P$ lies between $A$ and an interior
point of chord $BC$, we have $w>0$. Let $C'$ be the other intersection
of $AC$ with this circle, allowing $C'=C$ in case of tangency. Then
$AC'=w/AC$ on ray $AC$. Since $D$ is outside the circle and lies
between $A$ and $C$, we have $AD<AC'$. By power of a point,
$$
\frac{KD}{MD}=\frac{KD^2}{AD\cdot DC}
=\frac{DC\cdot DC'}{AD\cdot DC}
=\frac{AC'}{AD}-1=\frac wu-1.
$$
Similarly $LE/NE=w/v-1$. Thus the two ratios agree exactly when $u=v$.

Take $A=(0,a)$, $B=(-b,0)$, $C=(c,0)$, $P=(0,p)$, with $0<p<a$
and $b,c>0$. Intersecting the lines gives
$$
\frac{AD}{AC}=\frac{b(a-p)}{ab+cp},\qquad
\frac{AE}{AB}=\frac{c(a-p)}{ac+bp}.
$$
Hence
$$
u-v=\frac{a(a-p)(b^2-c^2)(ap-bc)}{(ab+cp)(ac+bp)}.
$$
As $b\ne c$, this vanishes precisely when $ap=bc$, or equivalently
$BP\perp AC$. This proves the assertion. $\square$

## Formalization

Put $d=AD/AC$, $e=AE/AB$. Along $AC$ the power of $D$ with respect to
$(BPC)$ equals $(1-d)(w-d\cdot AC^2)$. We use the analogous expression
for $E$ and both power identities for the second intersections.
-/

namespace Bariz.Turkey.TST2016.P1

/-- Power identities for a tangent of length k from a point a fraction d
of the way along a side of squared length u. The second segment has length m. -/
public structure Tangent (w d u k m : ℝ) : Prop where
  inside : 0 < d ∧ d < 1
  side : 0 < u
  length : 0 < k
  second : 0 < m
  touch : k ^ 2 = (1 - d) * (w - d * u)
  secant : k * m = d * (1 - d) * u

private lemma ratio {w d u k m : ℝ} (h : Tangent w d u k m) :
    k / m + 1 = w / (d * u) := by
  have hd := h.inside.1
  have hu := h.side
  have hm := h.second
  have hk := h.length
  field_simp
  apply mul_left_cancel₀ (mul_ne_zero hk.ne' (sub_pos.mpr h.inside.2).ne')
  linear_combination
    (d * u * (1 - d)) * h.touch + ((d * u - w) * (1 - d)) * h.secant

variable {a b c p d e w k l m n : ℝ}

private lemma criterion (ha : 0 < a) (hp : 0 < p) (lt : p < a)
    (hb : 0 < b) (hc : 0 < c)
    (bd : d * (a * b + c * p) = b * (a - p))
    (ce : e * (a * c + b * p) = c * (a - p)) :
    d * (a ^ 2 + c ^ 2) = e * (a ^ 2 + b ^ 2) ↔ b = c ∨ a * p = b * c := by
  have pos : 0 < (a * b + c * p) * (a * c + b * p) := by positivity
  have xy : 0 < a * (a - p) * (b + c) :=
    mul_pos (mul_pos ha (sub_pos.mpr lt)) (add_pos hb hc)
  have factor :
      (a * b + c * p) * (a * c + b * p) *
        (d * (a ^ 2 + c ^ 2) - e * (a ^ 2 + b ^ 2)) =
        a * (a - p) * (b + c) * ((b - c) * (a * p - b * c)) := by
    linear_combination
      (a * c + b * p) * (a ^ 2 + c ^ 2) * bd - (a * b + c * p) * (a ^ 2 + b ^ 2) * ce
  rw [← sub_eq_zero, ← mul_eq_zero_iff_left pos.ne', factor,
    mul_eq_zero_iff_left xy.ne', mul_eq_zero, sub_eq_zero, sub_eq_zero]

public theorem general (ha : 0 < a) (hp : 0 < p) (lt : p < a) (hb : 0 < b) (hc : 0 < c)
    (bd : d * (a * b + c * p) = b * (a - p))
    (ce : e * (a * c + b * p) = c * (a - p))
    (dk : Tangent w d (a ^ 2 + c ^ 2) k m) (el : Tangent w e (a ^ 2 + b ^ 2) l n) :
    k / m = l / n ↔ b = c ∨ a * p = b * c := by
  have hw : 0 < w := by
    have r := dk.touch
    have pos := dk.length
    have h := dk.inside
    have hs := dk.side
    have pw : 0 < w - d * (a ^ 2 + c ^ 2) :=
      pos_of_mul_pos_right (r ▸ sq_pos_of_pos pos) (sub_nonneg.mpr h.2.le)
    exact (mul_pos h.1 hs).trans (sub_pos.mp pw)
  rw [← add_left_inj (1 : ℝ), ratio dk, ratio el, div_eq_div_iff
    (mul_pos dk.inside.1 dk.side).ne' (mul_pos el.inside.1 el.side).ne',
    mul_right_inj' hw.ne', eq_comm, criterion ha hp lt hb hc bd ce]

/-- The distances b,c from the foot of the altitude differ exactly when AB and AC differ. -/
public theorem solution (ha : 0 < a) (hp : 0 < p) (lt : p < a) (hb : 0 < b) (hc : 0 < c)
    (hne : b ≠ c) (bd : d * (a * b + c * p) = b * (a - p))
    (ce : e * (a * c + b * p) = c * (a - p))
    (dk : Tangent w d (a ^ 2 + c ^ 2) k m) (el : Tangent w e (a ^ 2 + b ^ 2) l n) :
    k / m = l / n ↔ a * p = b * c := by
  rw [general ha hp lt hb hc bd ce dk el, or_iff_right hne]

end Bariz.Turkey.TST2016.P1
