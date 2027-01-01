module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Junior Mathematical Olympiad 2000, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h517021p2908478)

## Restatement

In triangle $ABC$, $\angle BAC=90^\circ$, $AB=24$ and $AC=10$.
Construct the square $BDEC$ on the opposite side of $BC$ from $A$.
The internal bisector of $\angle BAC$ meets $BC$ at $F$ and $DE$ at $G$.
Find the area of $BDGF$.

## Solution

Take $A=(0,0)$, $B=(24,0)$ and $C=(0,10)$. Rotating $BC$ clockwise
through $90^\circ$ gives $\overrightarrow{BD}=(10,24)$, so
$D=(34,24)$ and $E=(10,34)$. Write $u=BF/BC$ and $v=DG/DE$.
The bisector $y=x$ gives
$$
24-24u=10u,\qquad 34-24v=24+10v.
$$
Hence $u+v=1$. Since $BC=\sqrt{24^2+10^2}=26$, the trapezoid
has area $(BF+DG)BD/2=26^2/2=338$. $\square$
-/

namespace Bariz.Turkey.JMO2000.P1

public theorem solution {u v s : ℝ} (side : s ^ 2 = 24 ^ 2 + 10 ^ 2)
    (f : 24 - 24 * u = 10 * u) (g : 34 - 24 * v = 24 + 10 * v) :
    (s * u + s * v) * s / 2 = 338 := by
  have sum : u + v = 1 := by linarith
  rw [← mul_add, sum, mul_one, ← sq, side]
  norm_num

end Bariz.Turkey.JMO2000.P1
