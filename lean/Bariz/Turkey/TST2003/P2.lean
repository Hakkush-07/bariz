module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2003, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h528531p3007183)

## Restatement

The diagonals of a convex quadrilateral $ABCD$ meet at $K$.
Points $L,M,N$ on $AD,AC,BC$, respectively, satisfy
$KL\parallel AB$, $LM\parallel DC$ and $MN\parallel AB$.
Prove that
$$
\frac{[KLMN]}{[ABCD]}<\frac8{27}.
$$

## Solution

Take $K$ as origin, with $\overrightarrow{AC}$ and $\overrightarrow{DB}$
as basis. Then $A=(-p,0)$, $B=(0,x)$, $C=(1-p,0)$ and $D=(0,x-1)$
with $0<p,x<1$. By the three parallelisms,
$$
\begin{aligned}
L&=(-p(1-x),-x(1-x)),\\
M&=(x-p,0),\\
N&=(x(1-p),x(1-x)).
\end{aligned}
$$
In particular $KLMN$ is a parallelogram. Its diagonals are $KM,LN$,
so the ratio of areas is $2x(1-x)|x-p|$.

If $x\ge p$, this is less than $2x^2(1-x)\le8/27$ by AM-GM applied
to $x/2,x/2,1-x$. Otherwise replace $x,p$ by $1-x,1-p$ to obtain
the same bound. $\square$
-/

namespace Bariz.Turkey.TST2003.P2

private lemma bound {x p : ℝ} (hx : 0 < x) (lx : x < 1) (hp : 0 < p) :
    2 * x * (1 - x) * (x - p) < 8 / 27 := by
  have pos : 0 < 2 * x * (1 - x) * p := by positivity
  have sq : 0 ≤ (3 * x - 2) ^ 2 * (3 * x + 1) := by positivity
  linarith only [sq, pos]

public theorem solution {x p l u m n v : ℝ} (hx : 0 < x) (lx : x < 1)
    (hp : 0 < p) (lp : p < 1)
    (ad : p * u = (x - 1) * (l + p)) (kl : x * l = p * u)
    (lm : (m - l) * (1 - x) = -u * (1 - p))
    (bc : x * (n - (1 - p)) = -(1 - p) * v) (mn : x * (n - m) = p * v) :
    |m * (v - u)| < 8 / 27 := by
  have el : l = -p * (1 - x) := by linear_combination kl + ad
  have eu : u = -x * (1 - x) := by
    apply mul_left_cancel₀ hp.ne'
    linear_combination x * el - kl
  have em : m = x - p := by
    apply mul_right_cancel₀ (sub_pos.mpr lx).ne'
    linear_combination lm + (1 - x) * el - (1 - p) * eu
  have ev : v = x * (1 - x) := by
    linear_combination bc - mn - x * em
  rw [em, eu, ev, abs_lt]
  constructor
  · linarith only [bound (sub_pos.mpr lx) (by linarith : 1 - x < 1) (sub_pos.mpr lp)]
  · linarith only [bound hx lx hp]

end Bariz.Turkey.TST2003.P2
