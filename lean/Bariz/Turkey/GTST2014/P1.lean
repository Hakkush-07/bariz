module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Turkey EGMO Team Selection Test 2014, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1285617p6777084)

## Restatement

In a triangle $ABC$, let $D$ be the midpoint of $BC$. Line $AD$
meets the circumcircle of $ABC$ again at $E$. Reflect $E$ in $D$
to obtain $P$, and let $Q=CP\cap AB$. Prove that if the four distinct
points $A,C,D,Q$ are concyclic, then $BP\perp AC$.

## Solution

Set $D=(0,0)$, $B=(-1,0)$, $C=(1,0)$ and $A=(a,b)$. Write
$P=tA$ and $Q=B+u(A-B)$. By power at $D$ with respect to $(ABC)$
and at $B$ with respect to $(ACD)$, respectively,
$$
t(a^2+b^2)=1,\qquad u\big((a+1)^2+b^2\big)=2.
$$
On the other hand, $C,P,Q$ are collinear. Comparing the coordinates gives
$$
(ta-1)ub=tb\big(u(a+1)-2\big),
$$
so $u(1+t)=2t$. Dividing by $t$ yields $u(a^2+b^2+1)=2$.
Comparing this with the second power identity gives $a=0$. Finally
$$
\overrightarrow{BP}\cdot\overrightarrow{AC}
=(1+ta)(1-a)-tb^2=1-tb^2=0.
$$
$\square$
-/

namespace Bariz.Turkey.GTST2014.P1

/-- The circle through B and C has equation x²+y²+v y=1.
The one through D and C has equation x²+y²−x+w y=0. -/
public theorem solution {a b t u v w : ℝ} (hb : b ≠ 0) (hu : u ≠ 1)
    (hA : a ^ 2 + b ^ 2 + v * b = 1)
    (hE : (-t * a) ^ 2 + (-t * b) ^ 2 + v * (-t * b) = 1)
    (ht : 0 < t) (hA' : a ^ 2 + b ^ 2 - a + w * b = 0)
    (hQ : (u * (a + 1) - 1) ^ 2 + (u * b) ^ 2 - (u * (a + 1) - 1) + w * (u * b) = 0)
    (line : (t * a - 1) * (u * b) = t * b * (u * (a + 1) - 2)) :
    (1 + t * a) * (1 - a) + t * b * (-b) = 0 := by
  have h₁ : t * (a ^ 2 + b ^ 2) = 1 := by
    apply mul_left_cancel₀ (show 1 + t ≠ 0 by linarith)
    linear_combination t * hA + hE
  have h₂ : u * ((a + 1) ^ 2 + b ^ 2) = 2 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hu)
    linear_combination hQ - u * hA'
  have h₃ : u * (1 + t) = 2 * t := by
    apply mul_left_cancel₀ hb
    linear_combination -line
  have h₄ : u * (a ^ 2 + b ^ 2 + 1) = 2 := by
    apply mul_left_cancel₀ ht.ne'
    linear_combination u * h₁ + h₃
  have ha : a = 0 := by
    have h : u ≠ 0 := by intro h; rw [h] at h₂; linarith
    apply mul_left_cancel₀ h
    linear_combination (h₂ - h₄) / 2
  linear_combination (t - 1) * ha - h₁

end Bariz.Turkey.GTST2014.P1
