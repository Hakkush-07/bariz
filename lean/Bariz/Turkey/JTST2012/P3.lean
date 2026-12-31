module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey JBMO Team Selection Test 2012, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h481628p2697902)

## Restatement

Let $AB$ be a chord, other than a diameter, of a circle $\Gamma$ and
let $M$ be its midpoint. A point $C$ varies on $\Gamma$,
with $C\ne A,B$. The tangent at $A$ to the circumcircle of $CAM$ and
the tangent at $B$ to the circumcircle of $CBM$ meet at $P$.
Prove that the line $CP$ passes through a fixed point.

## Solution

Take $A=(-1,0)$, $B=(1,0)$ and let $(0,h)$ be the center of $\Gamma$.
Then $h\ne0$. Write $C=(x,y)$ and $P=(p,q)$. We have
$x^2+y^2=1+2hy$.

The circles through $C,M$ and either $A$ or $B$ have equations
$$
X^2+Y^2+X-uY=0,\qquad X^2+Y^2-X-vY=0,
$$
where $uy=x^2+y^2+x$ and $vy=x^2+y^2-x$. The two tangents give
$p+1=-uq$ and $p-1=vq$. Adding and subtracting yields
$$
yp=-xq,\qquad (1+2hy)q=-y.
$$
It follows that
$$
yp(hy+1)=-xq(hy+1)=xy(hq+1).
$$
As $y\ne0$, we obtain $p(q_0-y)=x(q_0-q)$ with $q_0=-1/h$.
Thus $CP$ always passes through $(0,-1/h)$, the intersection of
the tangents to $\Gamma$ at $A$ and $B$. $\square$
-/

namespace Bariz.Turkey.JTST2012.P3

public theorem solution {h : ℝ} (hh : h ≠ 0) :
    ∃ t : ℝ, ∀ x y p q u v : ℝ, y ≠ 0 →
      x ^ 2 + y ^ 2 = 1 + 2 * h * y →
      x ^ 2 + y ^ 2 + x - u * y = 0 →
      x ^ 2 + y ^ 2 - x - v * y = 0 →
      p + 1 = -u * q → p - 1 = v * q →
      y ≠ q ∧ p * (t - y) = x * (t - q) := by
  refine ⟨-1 / h, ?_⟩
  intro x y p q u v hy circle a b ta tb
  have first : y * p = -x * q := by
    linear_combination (y * ta + y * tb + q * a - q * b) / 2
  have second : (1 + 2 * h * y) * q = -y := by
    linear_combination (y * ta - y * tb + q * a + q * b) / 2 - q * circle
  constructor
  · rintro rfl
    have pos := add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_ne_zero hy)
    apply (add_pos pos one_pos).ne'
    apply mul_left_cancel₀ hy
    linear_combination second + y * circle
  · apply mul_left_cancel₀ (mul_ne_zero hy hh)
    rw [show y * h * (p * (-1 / h - y)) = -y * p * (1 + h * y) by
          field_simp
          ring,
        show y * h * (x * (-1 / h - q)) = -y * x * (1 + h * q) by
          field_simp
          ring]
    linear_combination x * second - (1 + h * y) * first

end Bariz.Turkey.JTST2012.P3
