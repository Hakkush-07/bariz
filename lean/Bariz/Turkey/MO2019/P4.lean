module

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey Mathematical Olympiad 2019, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1974230p13694588)

## Restatement

Let $AB=AC$ in a triangle $ABC$. Choose $M$ on the minor arc $AC$
of $(ABC)$, distinct from $A,C$. Let $E=BM\cap AC$ and let the
bisector of $\angle BMC$ meet $BC$ at $F$. If $\angle AFB=\angle CFE$,
prove that $ABC$ is equilateral.

## Solution

The triangles $ABF$ and $ECF$ are similar, so by the angle bisector
theorem,
$$
\frac{AB}{EC}=\frac{BF}{CF}=\frac{BM}{CM}.
$$
But $\angle ABM=\angle ACM=\angle ECM$, so $\triangle ABM\sim\triangle ECM$.
Hence
$$
\angle ACB=\angle AMB=\angle EMC=\angle BAC,
$$
which proves the result. $\square$

## Formalization

Here is a length calculation for the same argument. Take $B=(0,0)$,
$C=(1,0)$, $A=(1/2,h)$ and write $s=AB^2=AC^2$. Put $t=CE/CA$,
$f=BF$ and $M=uE$, so $E=(1-t/2,th)$. Comparing the cotangents of
the given angles gives $tf=1-f$, hence $CM=t\cdot BM$.
The circle equation gives $BM\cdot BE=1-t+ts$. We also get
$CM\cdot BE=ts$, forcing $s=1$.
-/

namespace Bariz.Turkey.MO2019.P4

/-- The equation of (ABC) is X²+Y² = X+(h²−1/4)Y/h.
Here b=BM, c=CM, s=AB² and M=u(1−t/2,th). -/
public structure Figure (h s t f u b c : ℝ) : Prop where
  inside : 0 < t ∧ t < 1 ∧ 0 < f
  lengths : 0 < h ∧ 0 < u ∧ 0 < b ∧ 0 < c
  side : s = 1 / 4 + h ^ 2
  onCircle : (u * (1 - t / 2)) ^ 2 + (u * t * h) ^ 2 =
    u * (1 - t / 2) + (h ^ 2 - 1 / 4) * u * t
  fromB : b ^ 2 = (u * (1 - t / 2)) ^ 2 + (u * t * h) ^ 2
  fromC : c ^ 2 = (u * (1 - t / 2) - 1) ^ 2 + (u * t * h) ^ 2
  bisects : f * c = (1 - f) * b
  angles : t * (f - 1 / 2) = 1 - t / 2 - f

public theorem solution {h s t f u b c : ℝ} (a : Figure h s t f u b c) :
    s = 1 := by
  obtain ⟨ht, ht', hf⟩ := a.inside
  obtain ⟨_, hu, _, _⟩ := a.lengths
  have ratio : c = t * b := by
    apply mul_left_cancel₀ hf.ne'
    linear_combination a.bisects - b * a.angles
  let e := 1 - t + t ^ 2 * s
  let d := 1 - t + t * s
  have found : b ^ 2 = u * d := by
    unfold d
    linear_combination a.fromB + a.onCircle - u * t * a.side
  have secant : u * e = d := by
    apply mul_left_cancel₀ hu.ne'
    unfold d e
    linear_combination a.onCircle + (u ^ 2 * t ^ 2 - u * t) * a.side
  have other : c ^ 2 = 1 + u * (t * s - 1) := by
    unfold d at found
    linear_combination a.fromC - a.fromB + found
  have prod : c ^ 2 * e = (t * s) ^ 2 := by
    unfold d e at *
    linear_combination (1 - t + t ^ 2 * s) * other + (t * s - 1) * secant
  have squares : d ^ 2 = s ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 ht.ne')
    rw [ratio, mul_pow, found] at prod
    linear_combination prod - t ^ 2 * d * secant
  have hs : 0 < s := by rw [a.side]; positivity
  have hd : 0 < d := add_pos (sub_pos.mpr ht') (mul_pos ht hs)
  have eq : d = s := by nlinarith
  apply mul_left_cancel₀ (sub_pos.mpr ht').ne'
  unfold d at eq
  linear_combination -eq

end Bariz.Turkey.MO2019.P4
