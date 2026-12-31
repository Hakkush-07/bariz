module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Turkey Team Selection Test 2014, Problem 7

[Problem on AoPS](https://artofproblemsolving.com/community/c6h580329p3426206)

## Restatement

Let $P$ be an interior point of an acute triangle $ABC$ such that
$\angle PAC=\angle PCB$. Let $D$ be the midpoint of $PC$, and set
$E=AP\cap BC$ and $Q=BP\cap DE$. Prove that
$\sin\angle BCQ=\sin\angle BAP$.

## Solution

Set $E=(0,0)$, $A=(a,0)$, $P=(p,0)$, $C=(x,y)$ and $B=(-tx,-ty)$
with $0<p<a$ and $t,y>0$. Comparing cotangents in the given equality,
$$
\frac{a-x}{y}=\frac{x^2+y^2-px}{py},
\qquad ap=x^2+y^2.
$$
As $D$ is the midpoint of $PC$, write $Q=q(P+C)$. The collinearity
of $B,P,Q$ gives $q=t(q-1)$. In particular $q\ne1$ and
$$
\overrightarrow{CQ}=(q-1)(C+tP).
$$
Consequently
$$
|\cot\angle BCQ|=\frac{|x^2+y^2+tpx|}{tpy}
=\frac{|a+tx|}{ty}=|\cot\angle BAP|.
$$
This proves the required equality of sines, regardless of the sign of
$q-1$. $\square$
-/

namespace Bariz.Turkey.TST2014.P7

public abbrev Point := ℝ × ℝ

/-- Nonnegative sine, expressed by the determinant and dot product. -/
@[expose] public noncomputable def sine (u v : Point) : ℝ :=
  let d := u.1 * v.2 - u.2 * v.1
  let c := u.1 * v.1 + u.2 * v.2
  Real.sqrt (d ^ 2 / (c ^ 2 + d ^ 2))

/-- The two pairs of directions are CB, CQ and AB, AP. -/
public theorem solution {x y a p t q : ℝ} (hp : 0 < p) (hy : 0 < y)
    (angle : (a - x) * (p * y) = (x ^ 2 + y ^ 2 - p * x) * y)
    (bp : (-t * x - p) * (q * y) = -t * y * (q * (p + x) - p)) :
    sine (-x, -y) (q * (p + x) - x, q * y - y) = sine (-t * x - a, -t * y) (-1, 0) := by
  have power : a * p = x ^ 2 + y ^ 2 := by
    apply mul_left_cancel₀ hy.ne'
    linear_combination angle
  have rel : q = t * (q - 1) := by
    apply mul_left_cancel₀ (mul_pos hp hy).ne'
    linear_combination -bp
  have nz : q - 1 ≠ 0 := by
    intro h
    rw [h, mul_zero] at rel
    linarith
  have det : -x * (q * y - y) - -y * (q * (p + x) - x) =
      -((q - 1) * p) * ((-t * x - a) * 0 - -t * y * (-1)) := by
    linear_combination p * y * rel
  have dot : -x * (q * (p + x) - x) + -y * (q * y - y) =
      -((q - 1) * p) * ((-t * x - a) * (-1) + -t * y * 0) := by
    linear_combination (q - 1) * power - p * x * rel
  dsimp [sine]
  rw [det, dot, mul_pow, mul_pow, ← mul_add,
    mul_div_mul_left _ _ (pow_ne_zero 2 (neg_ne_zero.mpr (mul_ne_zero nz hp.ne')))]

end Bariz.Turkey.TST2014.P7
