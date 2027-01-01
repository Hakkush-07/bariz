module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Mathematical Olympiad 1996, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h421467p2381053)

## Restatement

A square $ABCD$ has side $2$. Let $M\in AB$ and $N\in CD$.
Lines $CM,BN$ meet at $P$, and lines $AN,DM$ meet at $Q$.
Prove that $PQ\ge1$.

## Solution

Take the square $[0,2]^2$ with $A$ at the origin and $B=(2,0)$.
Write $M=(m,0)$ and $N=(n,2)$. The horizontal coordinate of $Q$ is
$mn/(m+n)$ by similarity. The distance of $P$ from the right side
is $(2-m)(2-n)/(4-m-n)$. For nonnegative $u,v$ with $u+v>0$,
$$
\frac{uv}{u+v}\le\frac{u+v}{4}
$$
by $(u-v)^2\ge0$. Thus these two distances sum to at most $1$,
and the horizontal separation of $P,Q$ is at least $1$. $\square$

## Formalization

The coordinates of $P,Q$ are $(p,y)$ and $(q,z)$. The inequalities
on $m+n$ exclude the two cases where a pair of defining lines
coincides.
-/

namespace Bariz.Turkey.MO1996.P2

open Real

private lemma projection {m n x y : ℝ} (pos : 0 < m + n)
    (l : 2 * x = n * y) (r : 2 * x = m * (2 - y)) : 4 * x ≤ m + n := by
  apply le_of_mul_le_mul_left _ pos
  linear_combination 2 * m * l + 2 * n * r + sq_nonneg (m - n)

public theorem solution {m n p q y z : ℝ} (lo : 0 < m + n) (hi : m + n < 4)
    (cm : 2 * (2 - p) = (2 - m) * (2 - y)) (bn : 2 * (2 - p) = (2 - n) * y)
    (an : 2 * q = n * z) (dm : 2 * q = m * (2 - z)) :
    1 ≤ √((p - q) ^ 2 + (y - z) ^ 2) := by
  have hq := projection lo an dm
  have hp := projection (by linarith : 0 < (2 - m) + (2 - n)) bn cm
  have sep : 1 ≤ p - q := by linarith
  rw [le_sqrt (by norm_num) (by positivity)]
  nlinarith [sq_nonneg (y - z)]

end Bariz.Turkey.MO1996.P2
