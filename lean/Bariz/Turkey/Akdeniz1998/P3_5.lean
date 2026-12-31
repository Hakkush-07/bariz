module

public import Mathlib.Analysis.Complex.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Akdeniz University Mathematical Olympiad 1998, High School 3, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1192088p5818921)

## Restatement

Let $P,N$ be the midpoints of $BC,CD$, respectively, in a convex quadrilateral
$ABCD$. Given that $AP+AN=d$, prove that the area of $ABCD$ is less than
$d^2/2$.

## Solution

The triangle $APN$ gives the desired estimate. Indeed,
$$
4[APN]=[ABC]+[ACD]+[ABD]>[ABCD].
$$
To see the equality, take $A$ as origin and write $X\times Y$ for the
determinant of the position vectors of $X$ and $Y$. In counterclockwise
order, twice the area of $AXY$ is $X\times Y$. Thus
$$
4P\times N=(B+C)\times(C+D)=B\times C+C\times D+B\times D.
$$
Consequently
$$
[ABCD]<4[APN]\le2\,AP\cdot AN\le\frac{(AP+AN)^2}2.
$$
$\square$
-/

namespace Bariz.Turkey.Akdeniz1998.P3_5

open scoped ComplexConjugate

@[expose] public noncomputable def cross (x y : ℂ) : ℝ := x.re * y.im - x.im * y.re

lemma bound (x y : ℂ) : cross x y ≤ ‖x‖ * ‖y‖ := by
  have h := Complex.im_le_norm (conj x * y)
  rw [norm_mul, Complex.norm_conj, Complex.mul_im, Complex.conj_im, Complex.conj_re] at h
  unfold cross
  linarith

/-- Put A at the origin. The three positive determinants encode the
orientations of ABC, ACD and ABD for a counterclockwise convex quadrilateral. -/
public theorem solution {B C D P N : ℂ} {d : ℝ}
    (abc : 0 < cross B C) (acd : 0 < cross C D) (abd : 0 < cross B D)
    (p : P = (B + C) / 2) (n : N = (C + D) / 2) (length : ‖P‖ + ‖N‖ = d) :
    |cross B C| / 2 + |cross C D| / 2 < d ^ 2 / 2 := by
  have areas : 4 * cross P N = cross B C + cross C D + cross B D := by
    simp [p, n, cross]
    ring
  rw [abs_of_pos abc, abs_of_pos acd, ← length]
  linarith [bound P N, sq_nonneg (‖P‖ - ‖N‖)]

end Bariz.Turkey.Akdeniz1998.P3_5
