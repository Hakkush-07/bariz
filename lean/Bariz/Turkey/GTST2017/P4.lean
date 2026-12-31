module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Turkey EGMO Team Selection Test 2017, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1455796p8375113)

## Restatement

Let $P$ be a point inside triangle $ABC$ such that $\angle BAP=\angle CAP$ and
$$
AB\cdot CP=AC\cdot BP=BC\cdot AP.
$$
Find all possible values of $\angle ABP$.

## Solution

**Answer.** $30^\circ$.

Let $D=AP\cap BC$ and put $c=\cos\angle BAP$, $x=AP/AB$, $y=AP/AC$.
Projecting $B,C$ onto $AP$ and using the angle bisector theorem gives
$$
AD=\frac{2AB\cdot AC}{AB+AC}c.
$$
Since $AP<AD$, we have $x+y<2c$.

Now $BP/AB=CP/AC$, so the cosine rule gives
$$
1+x^2-2cx=1+y^2-2cy,\qquad (x-y)(x+y-2c)=0.
$$
Thus $x=y$ and $AB=AC$. In particular $AD\perp BC$ and $BD=BC/2$.
From the other equality we obtain
$$
\sin\angle ABP=\frac{AP\sin\angle BAP}{BP}
=\frac{AB\sin\angle BAP}{BC}=\frac{BD}{BC}=\frac12.
$$
Since $\angle ABP<\angle ABC<90^\circ$, this gives $\angle ABP=30^\circ$.
An equilateral triangle with $P$ its center realizes this value. $\square$

## Formalization

Normalize $AP=1$. Then $B=(c,\sqrt{1-c^2})/x$ and $C=(c,-\sqrt{1-c^2})/y$.
The condition $x+y<2c$ puts $P$ inside the triangle. Write $r$ for the common
value of $BP/AB$, $CP/AC$ and $BC\cdot AP/(AB\cdot AC)$. The cosine of
$\angle ABP$ is $(1-cx)/r$ by the cosine rule.
-/

namespace Bariz.Turkey.GTST2017.P4

open Real

public structure Figure (x y c r : ℝ) : Prop where
  hx : 0 < x
  hy : 0 < y
  acute : 0 < c
  nondegenerate : c < 1
  inside : x + y < 2 * c
  hr : 0 < r
  bp : r ^ 2 = 1 + x ^ 2 - 2 * c * x
  cp : r ^ 2 = 1 + y ^ 2 - 2 * c * y
  bc : r ^ 2 = x ^ 2 + y ^ 2 - 2 * (2 * c ^ 2 - 1) * x * y

private lemma angle {x y c r : ℝ} (f : Figure x y c r) :
    arccos ((1 - c * x) / r) = π / 6 := by
  have eq : x = y := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr f.inside.ne)
    linear_combination f.cp - f.bp
  subst y
  have h : 0 < 1 - c * x := by
    have hx : x < 1 := by linarith [f.inside, f.nondegenerate]
    nlinarith [mul_lt_mul_of_pos_right f.nondegenerate f.hx]
  have value : (1 - c * x) / r = cos (π / 6) := by
    rw [cos_pi_div_six, div_eq_div_iff f.hr.ne' (by norm_num)]
    have hr := f.hr
    apply mul_left_cancel₀ (show (1 - c * x) * 2 + √3 * r ≠ 0 by positivity)
    linear_combination f.bc - 4 * f.bp - r ^ 2 * sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  rw [value, arccos_cos (by positivity) (by linarith [pi_pos])]

private lemma equilateral : Figure (√3 / 3) (√3 / 3) (√3 / 2) (√3 / 3) := by
  have p : 0 < √3 := by positivity
  have h := sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  refine ⟨by positivity, by positivity, by positivity, by nlinarith, by linarith,
    by positivity, ?_, ?_, ?_⟩
  · linear_combination h / 3
  · linear_combination h / 3
  · linear_combination (√3 ^ 2 / 9) * h

public theorem solution (θ : ℝ) :
    (∃ x y c r, Figure x y c r ∧ θ = arccos ((1 - c * x) / r)) ↔ θ = π / 6 := by
  constructor
  · rintro ⟨x, y, c, r, f, rfl⟩
    exact angle f
  · rintro rfl
    exact ⟨_, _, _, _, equilateral, (angle equilateral).symm⟩

end Bariz.Turkey.GTST2017.P4
