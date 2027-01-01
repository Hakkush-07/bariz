module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Combinatorics.HalesJewett
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.Linarith

/-!
# Turkey Mathematical Olympiad 1998, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h421458p2381006)

## Restatement

Each point of a circle is colored in one of three colors. Prove that
infinitely many isosceles triangles inscribed in the circle have all
three vertices of the same color.

## Solution

On the unit circle consider the points $P_n$ at angles $n$ radians,
$n=0,1,\ldots$. These are distinct since $\pi$ is irrational.

By van der Waerden's theorem, in any finite coloring of the positive
integers there is a monochromatic three-term arithmetic progression.
Apply this to the colors of the points, starting as far out in the
sequence as we please. We obtain three points $P_b,P_{b+d},P_{b+2d}$
of the same color, where $d>0$.

Rotation by $d$ radians takes the first chord to the second, so the
triangle is isosceles. Since the middle index can be arbitrarily
large, we get infinitely many different apices $P_{b+d}$. $\square$
-/

namespace Bariz.Turkey.MO1998.P3

open Complex

private noncomputable def point (n : ℕ) : ℂ := exp (n * I)

private lemma unit (n : ℕ) : ‖point n‖ = 1 := by
  simpa [point] using norm_exp_ofReal_mul_I n

private lemma distinct : Function.Injective point := by
  intro m n e
  obtain ⟨k, h⟩ := exp_eq_exp_iff_exists_int.mp e
  have angle : (m : ℝ) = n + k * (2 * Real.pi) := by
    simpa using congrArg Complex.im h
  by_cases zero : k = 0
  · rw [zero] at angle
    simpa using angle
  refine ((irrational_pi.intCast_mul (mul_ne_zero (by decide : (2 : ℤ) ≠ 0) zero)).ne_int
    ((m : ℤ) - n) ?_).elim
  push_cast
  linarith

private lemma chord (n d : ℕ) :
    ‖point (n + d) - point n‖ = ‖point (n + d + d) - point (n + d)‖ := by
  have move (k) : point (k + d) = point k * point d := by
    simp [point, add_mul, Complex.exp_add]
  rw [move (n + d), move n, ← sub_mul, norm_mul, unit, mul_one]

/-- We prove the stronger assertion that infinitely many points serve as apices. -/
public theorem solution (color : ℂ → Fin 3) :
    {y : ℂ | ∃ x z : ℂ, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ‖z‖ = 1 ∧ x ≠ y ∧ y ≠ z ∧ x ≠ z ∧
      color x = color y ∧ color y = color z ∧ ‖y - x‖ = ‖z - y‖}.Infinite := by
  intro finite
  obtain ⟨N, bound⟩ := (finite.preimage distinct.injOn).bddAbove
  obtain ⟨d, pos, b, c, h⟩ := Combinatorics.exists_mono_homothetic_copy
    ({0, 1, 2} : Finset ℕ) (fun n => color (point (n + N)))
  let i := b + N
  have x : color (point i) = c := by simpa [i] using h 0 (by simp)
  have y : color (point (i + d)) = c := by
    simpa [i, add_comm, add_left_comm, add_assoc] using h 1 (by simp)
  have z : color (point (i + d + d)) = c := by
    simpa [i, two_mul, mul_two, add_comm, add_left_comm, add_assoc] using h 2 (by simp)
  have hi : i + d ≤ N := by
    apply bound
    exact ⟨point i, point (i + d + d), unit _, unit _, unit _,
      distinct.ne (by omega), distinct.ne (by omega), distinct.ne (by omega),
      x.trans y.symm, y.trans z.symm, chord i d⟩
  omega

end Bariz.Turkey.MO1998.P3
