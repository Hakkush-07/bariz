module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey EGMO Team Selection Test 2018, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1588913p9840723)

## Restatement

Prove that for all positive real numbers $x,y,z$,
$$
\frac{x^2+1}{(x+y)^2+4(z+1)}+\frac{y^2+1}{(y+z)^2+4(x+1)}
+\frac{z^2+1}{(z+x)^2+4(y+1)}\ge\frac12.
$$

## Solution

Put $S=x^2+y^2+z^2+3$. We have
$$
2S-(x+y)^2-4(z+1)=(x-y)^2+2(z-1)^2\ge0.
$$
Thus each denominator is at most $2S$, and the numerators add up to $S$.
This gives the desired bound, with equality at $x=y=z=1$.
$\square$
-/

namespace Bariz.Turkey.GTST2018.P5

private lemma term {x y z s : ℝ} (hz : 0 < z) (hs : s = x ^ 2 + y ^ 2 + z ^ 2 + 3) :
    (x ^ 2 + 1) / (2 * s) ≤ (x ^ 2 + 1) / ((x + y) ^ 2 + 4 * (z + 1)) := by
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  linarith [sq_nonneg (x - y), sq_nonneg (z - 1)]

public theorem solution {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    1 / 2 ≤ (x ^ 2 + 1) / ((x + y) ^ 2 + 4 * (z + 1)) +
      (y ^ 2 + 1) / ((y + z) ^ 2 + 4 * (x + 1)) +
      (z ^ 2 + 1) / ((z + x) ^ 2 + 4 * (y + 1)) := by
  let s := x ^ 2 + y ^ 2 + z ^ 2 + 3
  have hs : 0 < s := by unfold s; positivity
  refine le_trans ?_ (add_le_add (add_le_add (term hz (s := s) rfl)
    (term hx (s := s) (by unfold s; ring))) (term hy (s := s) (by unfold s; ring)))
  rw [← add_div, ← add_div]
  apply le_of_eq
  field_simp
  unfold s
  ring

end Bariz.Turkey.GTST2018.P5
