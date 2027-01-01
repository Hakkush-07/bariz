module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Mathematical Olympiad 1997, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h433827p2451069)

## Restatement

In triangle $ABC$ the internal and external bisectors at $A$ meet
$BC$ at $D,E$. Let $O$ be the circumcenter of $ABC$ and $F$ the
midpoint of $DE$. A common tangent to the circumcircle and the
circle with diameter $DE$ touches them at points whose projections
on $FO$ are $P,Q$, respectively. If their common chord has length
$m$, prove that $PQ=m$.

## Solution

Use directed coordinates on $BC$ with $B=0,C=c,D=d,E=e$.
Writing $a=AB$ and $b=AC$, the angle bisector theorem gives
$(a+b)d=ac$ and $(a-b)e=ac$. Hence $2de=c(d+e)$. Put
$f=(d+e)/2$ and denote the radii by $R,r$. Then
$r^2=f^2-de=f^2-cf$. Since $O$ projects to $c/2$ on $BC$,
$$
OF^2=R^2-c^2/4+(f-c/2)^2=R^2+r^2.
$$

Now use $OF$ as the horizontal axis with $O=0$, $F=k>0$.
The common chord is perpendicular to this axis at coordinate $l$,
where $l^2+(m/2)^2=R^2$ and $(k-l)^2+(m/2)^2=r^2$.
Thus $kl=R^2$ and $km=2Rr$. The circles intersect, so both centers
are on the same side of the common tangent. Let $u$ be the horizontal
component of the unit normal pointing toward it. Then $ku=R-r$,
and the projected points have coordinates $Ru$ and $k+ru$.
Their separation is $(k^2-(R-r)^2)/k=2Rr/k=m$. $\square$
-/

namespace Bariz.Turkey.MO1997.P5

private lemma orthogonal {a b c d e R r k h : ℝ} (ha : 0 < a)
    (int : (a + b) * d = a * c) (ext : (a - b) * e = a * c)
    (circ : R ^ 2 = (c / 2) ^ 2 + h ^ 2) (diam : r ^ 2 = ((e - d) / 2) ^ 2)
    (centers : k ^ 2 = ((d + e) / 2 - c / 2) ^ 2 + h ^ 2) :
    k ^ 2 = R ^ 2 + r ^ 2 := by
  have harm : 2 * d * e = c * (d + e) := by
    apply mul_left_cancel₀ ha.ne'
    linear_combination e * int + d * ext
  linear_combination centers - circ - diam + harm / 2

public theorem solution {a b c d e R r k h l m u : ℝ} (ha : 0 < a)
    (int : (a + b) * d = a * c) (ext : (a - b) * e = a * c)
    (circ : R ^ 2 = (c / 2) ^ 2 + h ^ 2) (diam : r ^ 2 = ((e - d) / 2) ^ 2)
    (centers : k ^ 2 = ((d + e) / 2 - c / 2) ^ 2 + h ^ 2)
    (hk : 0 < k) (hR : 0 < R) (hr : 0 < r) (hm : 0 < m)
    (first : l ^ 2 + (m / 2) ^ 2 = R ^ 2) (second : (k - l) ^ 2 + (m / 2) ^ 2 = r ^ 2)
    (tangent : k * u = R - r) : |k + r * u - R * u| = m := by
  have orth := orthogonal ha int ext circ diam centers
  have mid : k * l = R ^ 2 := by linarith
  have sq : (k * m) ^ 2 = (2 * R * r) ^ 2 := by
    linear_combination 4 * k ^ 2 * first - 4 * (k * l + R ^ 2) * mid + 4 * R ^ 2 * orth
  have chord : k * m = 2 * R * r := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with e | e
    · exact e
    · linarith [mul_pos hk hm, mul_pos hR hr]
  have eq : k + r * u - R * u = m := by
    apply mul_left_cancel₀ hk.ne'
    linear_combination orth + (r - R) * tangent - chord
  rw [eq, abs_of_pos hm]

end Bariz.Turkey.MO1997.P5
