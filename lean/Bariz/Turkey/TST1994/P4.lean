module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 1994, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h396460p2204676)

## Restatement

Points $P,Q,R$ on the sides $AB,BC,CA$ of a triangle satisfy
$$
\frac{AP}{AB}=\frac{BQ}{BC}=\frac{CR}{CA}=k<\frac12.
$$
If $G$ is the centroid of $ABC$, find $[PQG]/[PQR]$.

## Solution

In vector notation $P=(1-k)A+kB$, $Q=(1-k)B+kC$ and $R=(1-k)C+kA$.
Adding gives $P+Q+R=A+B+C=3G$. Hence $G$ is also the centroid of
$PQR$, and the required ratio is $1/3$. $\square$

## Formalization

Use affine coordinates $A=(0,0)$, $B=(1,0)$, $C=(0,1)$. Both
determinants have the same sign, since the one for $PQR$ is
$3(k-1/2)^2+1/4$ and the other is one third of it.
-/

namespace Bariz.Turkey.TST1994.P4

@[expose] public noncomputable def twice (P Q R : ℝ × ℝ) : ℝ :=
  (Q.1 - P.1) * (R.2 - P.2) - (Q.2 - P.2) * (R.1 - P.1)

public theorem solution (k : ℝ) :
    twice (k, 0) (1 - k, k) (1 / 3, 1 / 3) /
      twice (k, 0) (1 - k, k) (0, 1 - k) = 1 / 3 := by
  have pos : 0 < twice (k, 0) (1 - k, k) (0, 1 - k) := by
    dsimp [twice]
    nlinarith [sq_nonneg (k - 1 / 2)]
  rw [div_eq_iff pos.ne']
  dsimp [twice]
  ring

end Bariz.Turkey.TST1994.P4
