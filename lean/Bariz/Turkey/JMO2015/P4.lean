module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Turkey Junior Mathematical Olympiad 2015, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1171270p5626360)

## Restatement

Let $D$ be the midpoint of $BC$ in triangle $ABC$. The circle through $D$ tangent
to $AB$ at $B$ and the circle through $D$ tangent to $AC$ at $C$ meet again at $M$.
Let $M'$ be the reflection of $M$ in $BC$. Prove that $M'$ lies on $AD$.

## Solution

Take $D=(0,0)$, $B=(-1,0)$, $C=(1,0)$ and $A=(a,b)$ with $b>0$.
The circle through $B,D$ has equation
$$
x^2+y^2+x+uy=0
$$
for some $u$. Its center is $(-1/2,-u/2)$. Since the radius at $B$ is
perpendicular to $AB$, we get $bu=a+1$. Similarly the second circle has
equation $x^2+y^2-x+vy=0$ with $bv=1-a$.

Subtracting the two equations at $M=(x,y)$ and multiplying by $b$ gives
$2bx+2ay=0$. Thus $M'=(x,-y)$ lies on $AD$. $\square$
-/

namespace Bariz.Turkey.JMO2015.P4

/-- The two tangent conditions and the equations of the two circles at M.
The last equality says (x,−y) is proportional to (a,b). -/
public theorem solution {a b x y u v : ℝ}
    (tB : b * u = a + 1) (tC : b * v = 1 - a)
    (cB : x ^ 2 + y ^ 2 + x + u * y = 0) (cC : x ^ 2 + y ^ 2 - x + v * y = 0) :
    b * x = a * (-y) := by
  linear_combination (b * (cB - cC) - y * (tB - tC)) / 2

end Bariz.Turkey.JMO2015.P4
