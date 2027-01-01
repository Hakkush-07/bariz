module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 1994, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h396459p2204671)

## Restatement

Let $AB$ be the diameter of a semicircle with center $O$. Take
$E$ between $O$ and $B$. The perpendicular to $AB$ at $E$
meets the semicircle at $D$. A circle internally tangent to
arc $BD$ touches $DE,EB$ at $K,C$, respectively. Prove that
$\angle EDC=\angle BDC$.

## Solution

Let $AE=a$, $EB=b$, $DE=d$, $DB=l$ and let $r=EC$ be the
small radius. Write $R=OB$ and $e=OE$, so $a=R+e$, $b=R-e$.
The small center is $r$ above $C$, hence internal tangency gives
$$
(e+r)^2+r^2=(R-r)^2,\qquad r^2+2ar=R^2-e^2=d^2=ab.
$$
Consequently
$$
r^2l^2-d^2(b-r)^2=b^2(r^2+2ar-d^2)=0.
$$
Taking positive square roots gives $EC/CB=DE/DB$. The converse
of the angle bisector theorem now yields the desired equality.
$\square$
-/

namespace Bariz.Turkey.TST1994.P2

public theorem solution {R e b r d l : ℝ} (hr : 0 < r) (hc : r < b)
    (hd : 0 < d) (hl : 0 < l) (eb : b = R - e)
    (onD : e ^ 2 + d ^ 2 = R ^ 2) (db : l ^ 2 = b ^ 2 + d ^ 2)
    (tangent : (e + r) ^ 2 + r ^ 2 = (R - r) ^ 2) :
    r / (b - r) = d / l := by
  have chord : d ^ 2 = (R + e) * b := by
    linear_combination onD - (R + e) * eb
  have key : r ^ 2 + 2 * (R + e) * r = d ^ 2 := by
    linear_combination tangent - onD
  have gap := sub_pos.mpr hc
  rw [div_eq_div_iff gap.ne' hl.ne']
  apply mul_right_cancel₀ (show 0 < r * l + d * (b - r) by positivity).ne'
  linear_combination r ^ 2 * db + b ^ 2 * key + 2 * b * r * chord

end Bariz.Turkey.TST1994.P2
