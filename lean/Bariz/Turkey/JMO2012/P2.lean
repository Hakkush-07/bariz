module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Turkey Junior Mathematical Olympiad 2012, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h512066p2875064)

## Restatement

In a convex quadrilateral $ABCD$ the diagonals meet at right angles at $E$.
A point $P\ne A$ on $AD$ satisfies $EP=EC$. The circumcircle of $BCD$
meets $AD$ again at $Q\ne A$. The circle through $A$ tangent to $EP$
at $P$ meets segment $AC$ again at $R$. If $B,R,Q$ are collinear, prove
that $\angle BCD=90^\circ$.

## Solution

Take $E=(0,0)$, $A=(-a,0)$, $B=(0,b)$, $C=(c,0)$ and $D=(0,-d)$,
where $a,b,c,d$ are positive. Write $R=(-r,0)$ and $Q=(-x,-y)$.
Then $x>0$ since $Q\ne D$. By the tangent and secant theorem,
$$
ar=EP^2=c^2.
$$
The lines $AD$ and $BR$ give $a(d-y)=dx$ and $r(b+y)=bx$ respectively.
Multiplying, we find that
$$
c^2(d-y)(b+y)=bdx^2.
$$

The circle through $B,C,D$ has equation
$$
X^2+(Y-b)(Y+d)+uX=0,\qquad cu=bd-c^2.
$$
At $Q$ we get $x^2-(b+y)(d-y)=ux$. Multiplying by $c^2$ and using the
previous identity yields
$$
(c^2-bd)x(x+c)=0.
$$
Thus $c^2=bd$, so $\overrightarrow{CB}\cdot\overrightarrow{CD}=0$.
$\square$
-/

namespace Bariz.Turkey.JMO2012.P2

/-- The circle through A and R has equation
X² + Y² + (a+r)X + vY + ar = 0. At P=(h,k) its normal is perpendicular to EP. -/
private lemma power {a r h k v : ℝ}
    (circle : h ^ 2 + k ^ 2 + (a + r) * h + v * k + a * r = 0)
    (tangent : (2 * h + a + r) * h + (2 * k + v) * k = 0) :
    a * r = h ^ 2 + k ^ 2 := by
  linear_combination circle - tangent

public theorem solution {a b c d r x y h k u v : ℝ} (hc : 0 < c) (hx : 0 < x)
    (length : h ^ 2 + k ^ 2 = c ^ 2)
    (circle : h ^ 2 + k ^ 2 + (a + r) * h + v * k + a * r = 0)
    (tangent : (2 * h + a + r) * h + (2 * k + v) * k = 0)
    (atC : c ^ 2 - b * d + u * c = 0)
    (atQ : x ^ 2 + (-y - b) * (-y + d) - u * x = 0)
    (ad : a * (d - y) = d * x) (br : r * (b + y) = b * x) :
    (-c) * (-c) + b * (-d) = 0 := by
  have ar := (power circle tangent).trans length
  have prod : c ^ 2 * (d - y) * (b + y) = b * d * x ^ 2 := by
    linear_combination -(d - y) * (b + y) * ar + r * (b + y) * ad + d * x * br
  apply mul_left_cancel₀ (mul_pos hx (add_pos hx hc)).ne'
  linear_combination c ^ 2 * atQ + c * x * atC + prod

end Bariz.Turkey.JMO2012.P2
