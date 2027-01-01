module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 1993, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h416874p2348797)

## Restatement

Let $M$ be the circumcenter of an acute triangle $ABC$.
The circumcircle of $BMA$ meets $BC,AC$ again at $P,Q$,
respectively. Prove that $CM\perp PQ$.

## Solution

Take $C$ as origin. For the second circle, power of a point
gives $\overline{CP}\cdot CB=\overline{CQ}\cdot CA$ with directed
lengths on the two lines. Thus, writing $P=tB$ and $Q=uA$,
we have $t|B|^2=u|A|^2$. But $2M\cdot B=|B|^2$ and
$2M\cdot A=|A|^2$ by the perpendicular bisectors. Subtraction
gives $2M\cdot(P-Q)=0$. $\square$

## Formalization

Write $a,b$ for $CA^2,CB^2$ and $x,y$ for $M\cdot A,M\cdot B$.
Restrict the circle equation $|X|^2-L(X)+d=0$ to the two lines,
with $i=L(A)$ and $j=L(B)$. We allow a repeated intersection
at a tangency, in which case the derivative of the quadratic
vanishes at the first root.
-/

namespace Bariz.Turkey.TST1993.P2

private lemma secant {a i d u : ℝ} (h : u ≠ 1 ∨ 2 * a = i)
    (first : a - i + d = 0) (second : u ^ 2 * a - u * i + d = 0) : u * a = d := by
  by_cases same : u = 1
  · rw [same]
    linarith [h.resolve_left (not_not.mpr same)]
  apply mul_left_cancel₀ (sub_ne_zero.mpr same)
  linear_combination second - u * first

public theorem solution {a b x y t u i j d : ℝ} (ma : 2 * x = a) (mb : 2 * y = b)
    (onA : a - i + d = 0) (onB : b - j + d = 0)
    (onP : t ^ 2 * b - t * j + d = 0) (onQ : u ^ 2 * a - u * i + d = 0)
    (hp : t ≠ 1 ∨ 2 * b = j) (hq : u ≠ 1 ∨ 2 * a = i) :
    t * y - u * x = 0 := by
  have bp := secant hp onB onP
  have aq := secant hq onA onQ
  linear_combination (t * mb - u * ma + bp - aq) / 2

end Bariz.Turkey.TST1993.P2
