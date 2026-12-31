module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Turkey Mathematical Olympiad 2012, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h508620p2858181)

## Restatement

Let $ABC$ be an isosceles triangle with $AB=AC$, and let $D$ be
the foot of the perpendicular from $A$ to $BC$. A point $P$ inside
triangle $ADC$ satisfies $\angle APB>90^\circ$ and
$\angle PBD+\angle PAD=\angle PCB$.
Lines $CP$ and $BP$ meet $AD$ at $Q$ and $R$, respectively.
Take $T$ on segment $AB$ and $S$ on ray $AP$ beyond $P$ such that
$$
\angle TRB=\angle DQC,\qquad \angle PSR=2\angle PAR.
$$
Prove that $RS=RT$.

## Solution

Normalize $D=(0,0)$, $B=(-1,0)$, $C=(1,0)$, $A=(0,h)$. Write
$P=(x,y)$, $R=(0,r)$, $Q=(0,q)$ and let $u=\tan\angle PAD=x/(h-y)$.
Thus $r=\tan\angle PBD$ and $q=\tan\angle PCB$. The angle sum gives
$$
q-r=u(1+qr).
$$
But $y=r(1+x)=q(1-x)$, so $q-r=x(q+r)$ and $y(q+r)=2qr$.
Substituting $x=u(h-y)$ and cancelling $u$ yields
$$
h(q+r)=1+3qr.
$$

Write $T=(-t,r+w)$. Then $ht+w=h-r$. The cotangent of $\angle TRB$
is $(t-rw)/(rt+w)$, and that of $\angle DQC$ is $q$. Hence
$(1-qr)t=(q+r)w$. Solving the two linear equations gives
$$
(t,w)=\frac{h-r}{2(1+qr)}(q+r,1-qr).
$$
Consequently
$$
RT^2=\frac{(h-r)^2}{4}
\left(1+\frac{(q-r)^2}{(1+qr)^2}\right)=\frac{(h-r)^2}{4}(1+u^2).
$$
On the other hand, writing $\alpha=\angle PAR$, the sine law in $ARS$ gives
$$
RS=AR\frac{\sin\alpha}{\sin2\alpha}=\frac{h-r}{2\cos\alpha}.
$$
Since $1/\cos^2\alpha=1+u^2$, this proves the claim. $\square$
-/

namespace Bariz.Turkey.MO2012.P2

/-- q and r are the intercepts on AD and the tangents of the angles at C and B. -/
private lemma height {x y h q r u : ℝ} (hu : 0 < u)
    (bp : y = r * (1 + x)) (cp : y = q * (1 - x))
    (ap : x = u * (h - y)) (sum : q - r = u * (1 + q * r)) :
    h * (q + r) = 1 + 3 * q * r := by
  apply mul_left_cancel₀ hu.ne'
  linear_combination sum - bp + cp - (q + r) * ap + u * (q * bp + r * cp)

private lemma left {h q r u t w : ℝ} (hq : 0 < q) (hr : 0 < r)
    (sum : q - r = u * (1 + q * r)) (rel : h * (q + r) = 1 + 3 * q * r)
    (ab : h * t + w = h - r) (angle : t - r * w = q * (r * t + w)) :
    4 * (t ^ 2 + w ^ 2) = (h - r) ^ 2 * (1 + u ^ 2) := by
  have first : 2 * (1 + q * r) * t = (h - r) * (q + r) := by
    linear_combination (q + r) * ab + angle - t * rel
  have second : 2 * (1 + q * r) * w = (h - r) * (1 - q * r) := by
    linear_combination (1 - q * r) * ab - h * angle - w * rel
  apply mul_left_cancel₀ (by positivity : (1 + q * r) ^ 2 ≠ 0)
  linear_combination (2 * (1 + q * r) * t + (h - r) * (q + r)) * first +
    (2 * (1 + q * r) * w + (h - r) * (1 - q * r)) * second +
    (h - r) ^ 2 * (q - r + u * (1 + q * r)) * sum

/-- S=(uz,h-z). The vectors SP and SR have directions (-u,1) and (-uz,z-a)
where a=AR. Compare their cotangent with cot(2α). -/
private lemma right {a u z : ℝ} (hu : 0 < u)
    (angle : 2 * u * (u * (u * z) + (z - a)) = (1 - u ^ 2) * (u * a)) :
    4 * ((u * z) ^ 2 + (a - z) ^ 2) = a ^ 2 * (1 + u ^ 2) := by
  apply mul_left_cancel₀ hu.ne'
  linear_combination (2 * z - a) * angle

/-- The conclusion compares the squared lengths of RS and RT. -/
public theorem solution {x y h q r u t w z : ℝ}
    (hu : 0 < u) (hq : 0 < q) (hr : 0 < r)
    (bp : y = r * (1 + x)) (cp : y = q * (1 - x))
    (ap : x = u * (h - y)) (sum : q - r = u * (1 + q * r))
    (ab : h * t + w = h - r) (trb : t - r * w = q * (r * t + w))
    (psr : 2 * u * (u * (u * z) + (z - (h - r))) = (1 - u ^ 2) * (u * (h - r))) :
    (u * z) ^ 2 + (h - r - z) ^ 2 = t ^ 2 + w ^ 2 := by
  have rel := height hu bp cp ap sum
  linarith only [left hq hr sum rel ab trb, right hu psr]

end Bariz.Turkey.MO2012.P2
