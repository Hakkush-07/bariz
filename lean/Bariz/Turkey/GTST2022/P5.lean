module

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Turkey EGMO Team Selection Test 2022, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2802963p24699182)

## Restatement

Let $A,B,C$ be distinct points on a semicircle. The tangents at $A,B$
meet the line of the diameter at $M,N$, respectively. The perpendiculars
to the diameter through $A,B$ meet $NC,MC$ at $R,S$, respectively.
If $RS$ meets the line of the diameter at $Z$, prove that $ZC$ is
tangent to the semicircle.

## Solution

Take the semicircle $x^2+y^2=1$, $y\ge0$. Denote the abscissas of
$A,B,C$ by $a,b,c$ and write $C=(c,h)$. The tangents at $A,B$ meet
the horizontal axis at $1/a,1/b$. Put $R=(a,r)$ and $S=(b,s)$.
Since $R$ lies on $NC$ and $S$ on $MC$,
$$
r(1-bc)=s(1-ac)=h(1-ab).
$$
Here $h>0$, since otherwise $RS$ would coincide with the diameter.
Also $1-ab>0$ since $a,b$ are distinct numbers in $[-1,1]$.

Writing $Z=(z,0)$ gives $(z-a)s=(z-b)r$. Multiply through by
$(1-ac)(1-bc)$ and cancel $h(1-ab)$. This yields
$$
(z-a)(1-bc)=(z-b)(1-ac),
$$
or $(a-b)(cz-1)=0$. Thus $cz=1$, precisely the condition that
$Z$ lie on the tangent at $C$. $\square$
-/

namespace Bariz.Turkey.GTST2022.P5

/-- M=(m,0), N=(n,0), R=(a,r), S=(b,s) and Z=(z,0). The tangent at C
has equation cx+hy=1, so we need to prove cz=1. -/
public structure Figure (a b c h m n r s z : ℝ) : Prop where
  bounds : a ^ 2 ≤ 1 ∧ b ^ 2 ≤ 1
  distinct : a ≠ b
  onC : c ^ 2 + h ^ 2 = 1
  height : 0 < h
  tangentA : a * m = 1
  tangentB : b * n = 1
  onNC : r * (c - n) = h * (a - n)
  onMC : s * (c - m) = h * (b - m)
  onRS : (z - a) * s = (z - b) * r

public theorem solution {a b c h m n r s z : ℝ} (f : Figure a b c h m n r s z) :
    c * z = 1 := by
  have hr : r * (1 - b * c) = h * (1 - a * b) := by
    linear_combination -b * f.onNC + (h - r) * f.tangentB
  have hs : s * (1 - a * c) = h * (1 - a * b) := by
    linear_combination -a * f.onMC + (h - s) * f.tangentA
  have pos : 0 < 1 - a * b := by
    nlinarith [f.bounds.1, f.bounds.2, sq_pos_of_ne_zero (sub_ne_zero.mpr f.distinct)]
  apply mul_left_cancel₀ (mul_ne_zero (sub_ne_zero.mpr f.distinct) (mul_pos f.height pos).ne')
  linear_combination (1 - a * c) * (1 - b * c) * f.onRS -
    (z - a) * (1 - b * c) * hs + (z - b) * (1 - a * c) * hr

end Bariz.Turkey.GTST2022.P5
