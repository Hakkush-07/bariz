module

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey Junior Mathematical Olympiad 2020, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2476073p20756550)

## Restatement

In an acute triangle $ABC$ with $AB<BC$, let $O$ be the circumcenter,
and let $D,E$ be the midpoints of $AB,AC$, respectively. Put
$K=OE\cap BC$, and let $OD$ meet $(OKB)$ again at $L$.
If $F$ is the foot of the perpendicular from $A$ to $KL$, prove that
$F$ lies on $DE$.

## Solution

We claim that $A$ lies on $(OKB)$. Indeed, using directed angles
modulo $180^\circ$, the perpendicularity $OK\perp AC$ and the
tangent-chord theorem give
$$
\angle BKO=90^\circ+\angle BCA=\angle BAO.
$$
Now $D,E,F$ are the feet from $A$ to $OL,OK,KL$, respectively.
Thus they are collinear by the Simson line theorem. $\square$

## Formalization

We give the coordinate calculation behind the two steps. With $O$ as
origin, put $A=(1,s)$, $B=(1,-s)$, $C=(c,d)$ and $K=(p,q)$.
Writing $K=B+t(C-B)$ and using $OK\parallel A+C$ gives $sp=(2t-1)q$.
Then $K\cdot(C-A)=0$ yields $p^2+q^2=(1+s^2)p$, the equation of
$(OAB)$. Thus $L=(1+s^2,0)$. The projection equations for $F=(x,y)$
now give $(x-1)(q+s)=y(p-1)$, i.e. $DF\parallel BC$.
-/

namespace Bariz.Turkey.JMO2020.P3

/-- The circle through O,K,B,L has equation x²+y² = lx+hy.
The coefficient l is the abscissa of L. -/
public structure Figure (s c d p q t l h x y : ℝ) : Prop where
  onBC : p - 1 = t * (c - 1) ∧ q + s = t * (d + s)
  onOE : p * (s + d) = q * (1 + c)
  equidistant : p * (c - 1) + q * (d - s) = 0
  noncollinear : q + s * p ≠ 0
  atB : 1 + s ^ 2 = l - h * s
  atK : p ^ 2 + q ^ 2 = l * p + h * q
  onKL : (x - l) * q + (l - p) * y = 0
  foot : (x - 1) * (l - p) = q * (y - s)

variable {s c d p q t l h x y : ℝ}

/-- The circle through O,K,B is symmetric about OD. -/
private lemma cyclic (f : Figure s c d p q t l h x y) : l = 1 + s ^ 2 ∧ h = 0 := by
  have eq : s * p = (2 * t - 1) * q := by
    linear_combination t * f.onOE + p * f.onBC.2 - q * f.onBC.1
  have circ : p ^ 2 + q ^ 2 = (1 + s ^ 2) * p := by
    linear_combination t * f.equidistant + p * f.onBC.1 + q * f.onBC.2 - s * eq
  have zero : h = 0 := by
    apply mul_right_cancel₀ f.noncollinear
    linear_combination circ - f.atK + p * f.atB
  exact ⟨by rw [f.atB, zero]; ring, zero⟩

/-- Simson line in coordinates. We first use KB in place of BC. -/
public theorem solution (f : Figure s c d p q t l h x y) :
    (x - 1) * (d + s) = y * (c - 1) := by
  obtain ⟨rfl, rfl⟩ := cyclic f
  have nz : t ≠ 0 ∧ q ≠ 0 := by
    have eq : q + s * p = 2 * t * q := by
      linear_combination t * f.onOE + p * f.onBC.2 - q * f.onBC.1
    have hn := eq.symm.trans_ne f.noncollinear
    exact ⟨right_ne_zero_of_mul (left_ne_zero_of_mul hn), right_ne_zero_of_mul hn⟩
  have circ : q ^ 2 = p * (1 + s ^ 2 - p) := by linear_combination f.atK
  have normal : q * (x - 1) = p * (y - s) := by
    apply mul_left_cancel₀ nz.2
    linear_combination (x - 1) * circ + p * f.foot
  have line : p * x + q * y = (1 + s ^ 2) * p := by
    apply mul_left_cancel₀ nz.2
    linear_combination p * f.onKL + y * circ
  have fx : (1 + s ^ 2) * (x - 1) = s ^ 2 * p - s * q := by
    linear_combination line + f.foot
  have fy : (1 + s ^ 2) * y = s * p + s ^ 2 * q := by
    linear_combination f.onKL - normal
  have parallel : (x - 1) * (q + s) = y * (p - 1) := by
    apply mul_left_cancel₀ (show 1 + s ^ 2 ≠ 0 by positivity)
    linear_combination (1 + s ^ 2) * normal + s * fx + fy
  apply mul_left_cancel₀ nz.1
  linear_combination parallel - (x - 1) * f.onBC.2 + y * f.onBC.1

end Bariz.Turkey.JMO2020.P3
