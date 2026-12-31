module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey Mathematical Olympiad 2015, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1173783p5650354)

## Restatement

Let $ABCD$ be a cyclic quadrilateral whose largest angle is at $D$.
Set $E=BC\cap AD$ and $F=AB\cap CD$. A point $P$ inside $ABCD$ satisfies
$$
\angle EPD=\angle FPD=\angle BAD.
$$
Let $O$ be the circumcenter of $ABCD$. Line $FO$ meets $AD,EP,BC$ at
$X,Q,Y$, respectively. If $\angle DQX=\angle CQY$, prove that
$\angle AEB=90^\circ$.

## Solution

Since $\angle D$ is the largest angle, the points occur in the orders
$E,D,A$, $E,C,B$, $F,D,C$ and $F,A,B$ on their respective lines.
In particular $P$ lies inside the angle $ADC$, whereas $E,F$ lie on
the rays opposite to $DA,DC$, so $P$ cannot lie on $EF$.

Take $F$ as the origin and $FO$ as the horizontal axis. Scale the figure
so that $D=(1,d)$, and put $C=(c,cd)$, $A=(a,b)$, $B=(ra,rb)$ and
$Q=(q,0)$. Here $d\ne0$, since otherwise $CD$ would be a diameter
and $\angle ADC$ would be acute.

Since $Q\ne F$, the lines $QD,QC$ are distinct. By the angle condition
they make equal angles with the horizontal, so reflecting
one of these lines in $FO$ gives the other. Thus
$$
(1-q)cd+(c-q)d=0,\qquad (1+c)q=2c.
$$
By power at $F$, $r(a^2+b^2)=c(1+d^2)$. Comparing the abscissae of
the circumcenter using the perpendicular bisectors of $CD$ and $AB$ gives
$$
(1+c)(1+d^2)a=(1+r)(a^2+b^2),
\qquad r(1+c)a=(1+r)c.
$$
Write $E=uA+vD$. Since $E$ lies on both $AD$ and $BC$,
$u+v=u/r+v/c=1$. Consequently
$$
(1+c)(ua+v)=c(u/r+v/c)+c(u+v)=2c.
$$
Thus $E$ and $Q$ have the same abscissa. They are distinct, since
otherwise $Q=X$. Hence $P=(q,p)$ for some $p$.

Put $h=1-q$ and $k=d-p$. Reflecting $PF$ in $PD$ gives the vertical
line $PE$, so $q(h^2-k^2)+2phk=0$. Multiplying by $(1+c)/2$ yields
$c(h^2-k^2)+(1-c)pk=0$. As $c-q=-ch$, we get
$$
\overrightarrow{PD}\cdot\overrightarrow{PC}
=-ch^2+k(ck+(c-1)p)=0.
$$
Finally $\angle EPD=\angle BAD=\angle ECD$, so $E,P,D,C$ are
concyclic. Thus $\angle DEC=\angle DPC=90^\circ$, as desired. $\square$

## Formalization

We encode both reflections using dot products in the coordinates above.
For the final cyclicity step we equate the directed cotangents at $P,C$
and verify the right angle at $E$ by algebra.
-/

namespace Bariz.Turkey.MO2015.P5

/-- E=(x,e) and P=(s,p) with the remaining coordinates as in the solution. -/
public structure Figure (a b c d e p q r s u v x : ℝ) : Prop where
  hc : 1 < c
  hr : 1 < r
  hd : d ≠ 0
  secants : r * (a ^ 2 + b ^ 2) = c * (1 + d ^ 2)
  center : (1 + c) * (1 + d ^ 2) * a = (1 + r) * (a ^ 2 + b ^ 2)
  ad : u + v = 1
  bc : c * u + r * v = r * c
  ex : x = u * a + v
  angleQ : (1 - q) * (c * d) + (c - q) * d = 0
  distinct : x ≠ q ∨ e ≠ 0
  epq : (x - q) * p = (s - q) * e
  bisector : (x - s) * (2 * (s * (1 - s) + p * (d - p)) * (d - p) -
      p * ((1 - s) ^ 2 + (d - p) ^ 2)) =
    (e - p) * (2 * (s * (1 - s) + p * (d - p)) * (1 - s) -
      s * ((1 - s) ^ 2 + (d - p) ^ 2))
  inside : p ≠ d * s
  diff : e ≠ p
  angles : ((x - s) * (1 - s) + (e - p) * (d - p)) * (d * x - e) =
    ((x - s) * (d - p) - (e - p) * (1 - s)) * (x - c + d * (e - c * d))

variable {a b c d e p q r s u v x : ℝ}

private lemma vertical (h : Figure a b c d e p q r s u v x) :
    (1 + c) * q = 2 * c ∧ x = q ∧ s = q := by
  have hq : (1 + c) * q = 2 * c := by
    apply mul_left_cancel₀ h.hd
    linear_combination -h.angleQ
  have ha : r * (1 + c) * a = (1 + r) * c := by
    apply mul_left_cancel₀ (show (1 + d ^ 2 : ℝ) ≠ 0 by positivity)
    linear_combination r * h.center + (1 + r) * h.secants
  have hx : x = q := by
    apply mul_left_cancel₀ (show r * (1 + c) ≠ 0 from
      mul_ne_zero (by linarith [h.hr]) (by linarith [h.hc]))
    linear_combination r * (1 + c) * h.ex + u * ha + h.bc + r * c * h.ad - r * hq
  have he := h.distinct.resolve_left (not_not.mpr hx)
  refine ⟨hq, hx, sub_eq_zero.mp ?_⟩
  apply mul_right_cancel₀ he
  linear_combination p * hx - h.epq

private lemma right_at_P (h : Figure a b c d e p q r q u v q) (hq : (1 + c) * q = 2 * c) :
    (q - 1) * (q - c) + (d - p) * (c * d - p) = 0 := by
  have h₁ : q * ((1 - q) ^ 2 - (d - p) ^ 2) + 2 * p * (1 - q) * (d - p) = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr h.diff)
    linear_combination -h.bisector
  have h₂ : c * ((1 - q) ^ 2 - (d - p) ^ 2) + (1 - c) * p * (d - p) = 0 := by
    linear_combination ((1 + c) * h₁ -
      ((1 - q) ^ 2 - (d - p) ^ 2 - 2 * p * (d - p)) * hq) / 2
  linear_combination (q - 1) * hq - h₂

/-- The dot product of ED and EC vanishes. -/
public theorem solution (h : Figure a b c d e p q r s u v x) :
    (1 - x) * (c - x) + (d - e) * (c * d - e) = 0 := by
  obtain ⟨hq, rfl, hs⟩ := vertical h
  subst s
  have cot : (d - p) * (d * x - e) = (x - 1) * (x - c + d * (e - c * d)) := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr h.diff)
    linear_combination h.angles
  have hp := right_at_P h hq
  have sum : p + e = (c + 1) * d := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr h.inside)
    linear_combination cot + hp
  linear_combination hp + (e - p) * sum

end Bariz.Turkey.MO2015.P5
