module

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2019, Problem 7

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1810150p12054583)

## Restatement

Let $ABC$ be a triangle with $\angle ACB=90^\circ$, and let $D$ be the
foot of the altitude from $C$. Reflect $D$ in $AC$ and $BC$ to obtain
$E$ and $F$, respectively. Let $O_1,O_2$ be the circumcenters of
$ECB,FCA$, respectively. Prove that $2O_1O_2=AB$.

## Solution

Take $C=(0,0)$, $A=(a,0)$, $B=(0,b)$ and $D=(x,y)$. Since $D$ lies on
the circles with diameters $AC$ and $BC$, we have
$$
x^2+y^2=ax=by.
$$
Now $E=(x,-y)$ and $F=(-x,y)$. Write $O_1=(u,b/2)$, as $O_1B=O_1C$.
Using $O_1C=O_1E$ gives
$$
2ux-by=x^2+y^2,
$$
so $u=a$. Similarly $O_2=(a/2,b)$. Hence
$4O_1O_2^2=a^2+b^2=AB^2$. $\square$
-/

namespace Bariz.Turkey.TST2019.P7

/-- D=(x,y) is the foot, O₁=(u,b/2) and O₂=(a/2,v). -/
public structure Figure (a b x y u v : ℝ) : Prop where
  inside : 0 < x ∧ 0 < y
  rightA : x * (a - x) - y ^ 2 = 0
  rightB : y * (b - y) - x ^ 2 = 0
  equalE : (u - x) ^ 2 + (b / 2 + y) ^ 2 = u ^ 2 + (b / 2) ^ 2
  equalF : (a / 2 + x) ^ 2 + (v - y) ^ 2 = (a / 2) ^ 2 + v ^ 2

public theorem solution {a b x y u v : ℝ} (h : Figure a b x y u v) :
    4 * ((u - a / 2) ^ 2 + (b / 2 - v) ^ 2) = a ^ 2 + b ^ 2 := by
  have ha : u = a := by
    apply mul_left_cancel₀ h.inside.1.ne'
    linear_combination (-h.equalE + h.rightB - 2 * h.rightA) / 2
  have hb : v = b := by
    apply mul_left_cancel₀ h.inside.2.ne'
    linear_combination (-h.equalF + h.rightA - 2 * h.rightB) / 2
  rw [ha, hb]
  ring

end Bariz.Turkey.TST2019.P7
