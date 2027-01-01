module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Junior Mathematical Olympiad 2002, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h517068p2908770)

## Restatement

In trapezoid $ABCD$ with $AD\parallel BC$, the diagonals have lengths
$AC=8$ and $BD=6$. Let $P,S$ be the midpoints of $AD,BC$, respectively.
If $PS=5$, find the area of $ABCD$.

## Solution

Write $u=\overrightarrow{AC}$ and $v=\overrightarrow{DB}$.
Then $u+v=2\overrightarrow{PS}$. Since
$$
|u+v|^2=100=8^2+6^2=|u|^2+|v|^2,
$$
the diagonals are perpendicular. Thus the area is $8\cdot6/2=24$.
$\square$
-/

namespace Bariz.Turkey.JMO2002.P1

public theorem solution {x y u v : ℝ}
    (ac : x ^ 2 + y ^ 2 = 8 ^ 2) (db : u ^ 2 + v ^ 2 = 6 ^ 2)
    (ps : (x + u) ^ 2 + (y + v) ^ 2 = (2 * 5) ^ 2) :
    |x * v - y * u| / 2 = 24 := by
  have perp : x * u + y * v = 0 := by
    linear_combination (ps - ac - db) / 2
  have sq : (x * v - y * u) ^ 2 = 48 ^ 2 := by
    linear_combination (u ^ 2 + v ^ 2) * ac + 8 ^ 2 * db - (x * u + y * v) * perp
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with h | h <;> rw [h] <;> norm_num

end Bariz.Turkey.JMO2002.P1
