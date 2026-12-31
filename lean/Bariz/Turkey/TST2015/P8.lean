module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2015, Problem 8

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1072730p4670817)

## Restatement

In triangle $ABC$ with $AC>BC>AB$, let $I$ and $O$ be the incenter and
circumcenter. The incircle touches $BC,CA,AB$ at $D,E,F$, respectively.
Reflect $A$ in $F$ and $E$ to obtain $F_1$ and $E_1$, respectively.
The circle through $F_1$ tangent to $BC$ at $D$ meets $AB$ again at
$F_2$, and the circle through $E_1$ tangent to $BC$ at $D$ meets $AC$
again at $E_2$, counting a tangency twice. Let $P,Q$ be the midpoints
of $OE,IF$, respectively. Prove that
$$
AB+AC=2BC\quad\Longleftrightarrow\quad PQ\perp E_2F_2.
$$

## Solution

Let $a=BC$, $b=CA$, $c=AB$ and $d=AE=AF=(b+c-a)/2$. Take $A$ as
the origin and let $u,v$ be unit vectors along $AB,AC$, respectively.
Write $F_2=fu$ and $E_2=ev$, using directed lengths. By power at $B$,
$$
(2d-c)(f-c)=BD^2=(c-d)^2,
$$
so $(2d-c)f=d^2$. Similarly $(2d-b)e=d^2$.

Since $F,E$ are the projections of $I$, and the midpoints of $AB,AC$
are the projections of $O$, we have
$$
I\cdot u=I\cdot v=d,\qquad O\cdot u=c/2,\qquad O\cdot v=b/2.
$$
Thus $(I-O)\cdot(fu-ev)=0$ by the two power identities. Now
$2\overrightarrow{PQ}=I-O+d(u-v)$, so
$$
2\overrightarrow{PQ}\cdot\overrightarrow{E_2F_2}
=d(1-u\cdot v)(f+e).
$$
The first two factors are positive. Moreover,
$$
f+e=\frac{d^2(4d-b-c)}{(2d-c)(2d-b)},
$$
where $2d-c=b-a>0$ and $2d-b=c-a<0$. Hence the lines are
perpendicular precisely when $4d=b+c$, or $b+c=2a$. $\square$

## Formalization

A vector $X$ is recorded by its two projections $X\cdot u,X\cdot v$.
These determine it since $u,v$ are independent. We write $t=u\cdot v$.
-/

namespace Bariz.Turkey.TST2015.P8

public structure Figure (a b c d e f t pu pv qu qv : ℝ) : Prop where
  length : 0 < d
  order : c < a ∧ a < b
  angle : t < 1
  tangents : 2 * d = b + c - a
  atB : (2 * d - c) * (f - c) = (c - d) ^ 2
  atC : (2 * d - b) * (e - b) = (b - d) ^ 2
  p₁ : 2 * pu = c / 2 + d * t
  p₂ : 2 * pv = b / 2 + d
  q₁ : 2 * qu = d + d
  q₂ : 2 * qv = d + d * t

/-- The dot product with E₂F₂ is f times the first projection minus e times the second. -/
public theorem solution {a b c d e f t pu pv qu qv : ℝ} (h : Figure a b c d e f t pu pv qu qv) :
    c + b = 2 * a ↔ f * (qu - pu) - e * (qv - pv) = 0 := by
  have hf : (2 * d - c) * f = d ^ 2 := by linear_combination h.atB
  have he : (2 * d - b) * e = d ^ 2 := by linear_combination h.atC
  have dot : 2 * (f * (qu - pu) - e * (qv - pv)) = d * (1 - t) * (f + e) := by
    linear_combination f * (h.q₁ - h.p₁) - e * (h.q₂ - h.p₂) + (hf - he) / 2
  have sum : (2 * d - b) * (2 * d - c) * (f + e) = d ^ 2 * (4 * d - b - c) := by
    linear_combination (2 * d - b) * hf + (2 * d - c) * he
  have den : (2 * d - b) * (2 * d - c) ≠ 0 := mul_ne_zero
    (by linarith [h.order.1, h.tangents]) (by linarith [h.order.2, h.tangents])
  have pos := mul_pos h.length (sub_pos.mpr h.angle)
  rw [← mul_eq_zero_iff_left (two_ne_zero : (2 : ℝ) ≠ 0), dot, mul_eq_zero_iff_left pos.ne',
    ← mul_eq_zero_iff_left den, sum, mul_eq_zero_iff_left (pow_ne_zero 2 h.length.ne')]
  constructor <;> intro e <;> linarith [h.tangents]

end Bariz.Turkey.TST2015.P8
