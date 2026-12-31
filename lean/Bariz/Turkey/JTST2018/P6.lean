module

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey JBMO Team Selection Test 2018, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1708268p11004647)

## Restatement

Let $E$ be a point inside a parallelogram $ABCD$ such that
$\angle BAE=\angle BCE$. Prove that the circumcenters of
$ABE,BCE,CDE,DAE$ are concyclic.

## Solution

Let $U$ be the intersection of $AB$ with the parallel to $AD$ through
$E$, and $V$ the intersection of $AD$ with the parallel to $AB$ through
$E$. Write $AU=x$, $UB=s$, $AV=y$, $VD=t$, and let $\theta=\angle BAD$.
Comparing the cotangents of the two given angles gives
$$
\frac{x+y\cos\theta}{y\sin\theta}
=\frac{t+s\cos\theta}{s\sin\theta},
\qquad xs=yt.
$$
But then
$$
\cot\angle CBE=\frac{y-s\cos\theta}{s\sin\theta}
=\frac{x-t\cos\theta}{t\sin\theta}=\cot\angle CDE,
$$
and similarly $\angle DCE=\angle DAE$, since $s/t=y/x$.

Now the circumcircles of $ABE$ and $BCE$ have the same radius by
the sine rule applied to their common chord $BE$. Applying the same
argument to the chords $CE$ and $DE$ gives equality of all four radii.
The four centers therefore lie on a circle centered at $E$. $\square$

## Formalization

Write $a,b,c,d$ for the squares of $EA,EB,EC,ED$, and $w=\cos\theta$.
For a triangle with base $AB$ and altitude $y\sin\theta$, the squared
circumradius is $ab/(4y^2\sin^2\theta)$. We compare the four such
expressions directly.
-/

namespace Bariz.Turkey.JTST2018.P6

/-- The four squared distances, the equal cotangents and the four
circumradius formulas, with the denominators cleared. -/
public structure Figure (x s y t w a b c d r₁ r₂ r₃ r₄ : ℝ) : Prop where
  hx : 0 < x
  hs : 0 < s
  hy : 0 < y
  ht : 0 < t
  sine : 0 < 1 - w ^ 2
  ae : a = x ^ 2 + y ^ 2 + 2 * w * x * y
  be : b = s ^ 2 + y ^ 2 - 2 * w * s * y
  ce : c = s ^ 2 + t ^ 2 + 2 * w * s * t
  de : d = x ^ 2 + t ^ 2 - 2 * w * x * t
  angle : (x + y * w) * s = (t + s * w) * y
  abe : 4 * (1 - w ^ 2) * y ^ 2 * r₁ ^ 2 = a * b
  bce : 4 * (1 - w ^ 2) * s ^ 2 * r₂ ^ 2 = b * c
  cde : 4 * (1 - w ^ 2) * t ^ 2 * r₃ ^ 2 = c * d
  dae : 4 * (1 - w ^ 2) * x ^ 2 * r₄ ^ 2 = d * a

/-- The squared distances of the four centers from E coincide. -/
public theorem solution {x s y t w a b c d r₁ r₂ r₃ r₄ : ℝ}
    (f : Figure x s y t w a b c d r₁ r₂ r₃ r₄) :
    r₁ ^ 2 = r₂ ^ 2 ∧ r₂ ^ 2 = r₃ ^ 2 ∧ r₃ ^ 2 = r₄ ^ 2 := by
  have key : x * s = y * t := by linear_combination f.angle
  have ac : a * s ^ 2 = c * y ^ 2 := by
    linear_combination s ^ 2 * f.ae - y ^ 2 * f.ce + (x * s + y * t + 2 * w * s * y) * key
  have bd : b * t ^ 2 = d * s ^ 2 := by
    linear_combination t ^ 2 * f.be - s ^ 2 * f.de - (x * s + y * t - 2 * w * s * t) * key
  have ca : c * x ^ 2 = a * t ^ 2 := by
    linear_combination x ^ 2 * f.ce - t ^ 2 * f.ae + (x * s + y * t + 2 * w * x * t) * key
  have h := f.sine
  have hx := f.hx
  have hy := f.hy
  have hs := f.hs
  have ht := f.ht
  refine ⟨?_, ?_, ?_⟩
  · apply mul_left_cancel₀ (show 4 * (1 - w ^ 2) * s ^ 2 * y ^ 2 ≠ 0 by positivity)
    linear_combination s ^ 2 * f.abe - y ^ 2 * f.bce + b * ac
  · apply mul_left_cancel₀ (show 4 * (1 - w ^ 2) * s ^ 2 * t ^ 2 ≠ 0 by positivity)
    linear_combination t ^ 2 * f.bce - s ^ 2 * f.cde + c * bd
  · apply mul_left_cancel₀ (show 4 * (1 - w ^ 2) * t ^ 2 * x ^ 2 ≠ 0 by positivity)
    linear_combination x ^ 2 * f.cde - t ^ 2 * f.dae + d * ca

end Bariz.Turkey.JTST2018.P6
