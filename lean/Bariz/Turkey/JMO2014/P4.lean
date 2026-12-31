module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Turkey Junior Mathematical Olympiad 2014, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h614166p3654330)

## Restatement

Let $ABC$ be an acute triangle with orthocenter $H$. Take distinct points
$D,E$ on segment $BC$. The circle $(BHC)$ meets segments $AD,AE$ at
$P,Q$, respectively. Suppose that
$$
BD^2+CD^2=2DP\cdot DA,\qquad BE^2+CE^2=2EQ\cdot EA.
$$
Prove that $BP=CQ$.

## Solution

Let $R,S$ be the other intersections of lines $AD,AE$ with $(BHC)$,
respectively. Since $D$ is in the closed disk, $D$ lies between $P$ and
$R$, with equality allowed. By power at $D$,
$$
DP\cdot AR=DP\cdot DA+DP\cdot DR
=\frac{BD^2+CD^2}{2}+BD\cdot CD=\frac{BC^2}{2}.
$$
Likewise $EQ\cdot AS=BC^2/2$. By power at $A$, we also have
$AP\cdot AR=AQ\cdot AS$. Dividing gives $AP/DP=AQ/EQ$.

The point $A$ lies outside $(BHC)$, since the altitude from $A$ meets
the circle at $H$ and at a point on the opposite side of $BC$.
Thus $P,Q$ are distinct and $PQ\parallel BC$. Since $B,P,Q,C$ lie on
the same circle, reflection in the perpendicular bisector of $BC$
interchanges $P,Q$ as well as $B,C$, giving $BP=CQ$. $\square$

## Formalization

We prove the same result for any circle through $B,C$ with $A$ outside.
Set $B=(-1,0)$, $C=(1,0)$, $A=(a,b)$, $D=(d,0)$, $E=(e,0)$ and put
$t=DP/DA$, $u=EQ/EA$. The circle has equation $x^2+y^2-wy=1$.
-/

namespace Bariz.Turkey.JMO2014.P4

variable {a b w d e t u : ℝ}

@[expose] public def power (w x y : ℝ) : ℝ := x ^ 2 + y ^ 2 - w * y - 1

/-- The two conditions on a point of the segment from (d, 0) to (a, b). -/
public structure Cut (a b w d t : ℝ) : Prop where
  onCircle : power w (d + t * (a - d)) (t * b) = 0
  lengths : (1 + d) ^ 2 + (1 - d) ^ 2 = 2 * t * ((a - d) ^ 2 + b ^ 2)

private lemma fraction (h : Cut a b w d t) : t * (power w a b + 2) = 2 := by
  have p := h.onCircle
  unfold power at p ⊢
  linear_combination p - (1 - t) * h.lengths / 2

/-- Equality of the squared distances BP and CQ. -/
public theorem solution (outside : 0 < power w a b) (ne : d ≠ e)
    (hp : Cut a b w d t) (hq : Cut a b w e u) :
    (d + t * (a - d) + 1) ^ 2 + (t * b) ^ 2 =
      (e + u * (a - e) - 1) ^ 2 + (u * b) ^ 2 := by
  have f := fraction hp
  have eq : t = u := mul_right_cancel₀ (by linarith : power w a b + 2 ≠ 0)
    (f.trans (fraction hq).symm)
  subst u
  have nt : 1 - t ≠ 0 := by
    intro same
    rw [sub_eq_zero.mp same |>.symm] at f
    linarith
  let x := d + t * (a - d)
  let y := e + t * (a - e)
  have diff : x - y ≠ 0 := by
    rw [show x - y = (1 - t) * (d - e) by unfold x y; ring]
    exact mul_ne_zero nt (sub_ne_zero.mpr ne)
  have sum : x + y = 0 := by
    apply mul_left_cancel₀ diff
    have p := hp.onCircle
    have q := hq.onCircle
    unfold x y
    unfold power at p q
    linear_combination p - q
  change (x + 1) ^ 2 + _ = (y - 1) ^ 2 + _
  rw [show x = -y by linarith]
  ring

end Bariz.Turkey.JMO2014.P4
