module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 1997, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h448859p2526257)

## Restatement

A convex pentagon $ABCDE$ is inscribed in a unit circle with
diameter $AE$. Given $AB=a$, $BC=b$, $CD=c$, $DE=d$ and
$ab=cd=1/4$, express $AC+CE$ in terms of $a,b,c,d$.

## Solution

Put $x=AC$, $y=CE$. By Ptolemy's theorem in $ABCE$ and $ACDE$,
$$
x\cdot BE=ay+2b,\qquad y\cdot AD=dx+2c.
$$
Square these equalities and use $BE^2=4-a^2$, $AD^2=4-d^2$
and $x^2+y^2=4$ to obtain
$$
x^2=a^2+b^2+aby,\qquad y^2=c^2+d^2+cdx.
$$
Adding and using $ab=cd=1/4$ gives
$AC+CE=4(4-a^2-b^2-c^2-d^2)$. $\square$
-/

namespace Bariz.Turkey.TST1997.P4

public theorem solution {a b c d x y u v : ℝ} (ab : a * b = 1 / 4) (cd : c * d = 1 / 4)
    (ace : x ^ 2 + y ^ 2 = 4) (abe : a ^ 2 + u ^ 2 = 4) (ade : d ^ 2 + v ^ 2 = 4)
    (abce : x * u = a * y + 2 * b) (acde : y * v = d * x + 2 * c) :
    x + y = 4 * (4 - a ^ 2 - b ^ 2 - c ^ 2 - d ^ 2) := by
  have ex : x ^ 2 = a ^ 2 + b ^ 2 + y / 4 := by
    linear_combination ((x * u + a * y + 2 * b) * abce - x ^ 2 * abe + a ^ 2 * ace) / 4 +
      y * ab
  have ey : y ^ 2 = c ^ 2 + d ^ 2 + x / 4 := by
    linear_combination ((y * v + d * x + 2 * c) * acde - y ^ 2 * ade + d ^ 2 * ace) / 4 +
      x * cd
  linarith

end Bariz.Turkey.TST1997.P4
