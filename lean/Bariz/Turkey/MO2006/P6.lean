module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.NumberTheory.Niven
import Mathlib.Tactic.Linarith

/-!
# Turkey Mathematical Olympiad 2006, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h127271p722412)

## Restatement

Find all triangles whose side lengths, area and angle measures in degrees
are rational.

## Solution

There are no such triangles.

Take an acute angle $A$ of such a triangle. By the cosine law and the
area formula, both
$$
\cos A=\frac{b^2+c^2-a^2}{2bc},\qquad \sin A=\frac{2\Delta}{bc}
$$
are rational. Since $A$ is a rational multiple of $\pi$, Niven's theorem
gives $\cos A=\sin A=1/2$, contradicting $\cos^2 A+\sin^2 A=1$.

To see why Niven's theorem applies, put $z=e^{iA}$. Both $z$ and $z^{-1}$
are roots of unity and hence algebraic integers. Thus $2\cos A=z+z^{-1}$
is an algebraic integer. Being rational, it is an integer, and for acute
$A$ it must be $1$. Apply the same argument to the complementary angle
for $\sin A$. $\square$
-/

namespace Bariz.Turkey.MO2006.P6

open Real

/-- The cosine law and area formula for angle A opposite side a. -/
@[expose] public def RationalAngle (a b c area : ℚ) (A : ℝ) : Prop :=
  0 < A ∧ (∃ r : ℚ, A = r * π) ∧
    cos A = (((b ^ 2 + c ^ 2 - a ^ 2) / (2 * b * c) : ℚ) : ℝ) ∧
    sin A = (((2 * area) / (b * c) : ℚ) : ℝ)

private lemma not_acute {a b c area : ℚ} {A : ℝ} (h : RationalAngle a b c area A) :
    π / 2 ≤ A := by
  obtain ⟨pos, deg, hc, hs⟩ := h
  by_contra! small
  have unique {x : ℝ} (hx : x ∈ ({-1, -1 / 2, 0, 1 / 2, 1} : Set ℝ))
      (lo : 0 < x) (hi : x < 1) : x = 1 / 2 := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with h | h | h | h | h <;> linarith
  have lt {t : ℝ} (h₁ : 0 < t) (h₂ : t ≤ π) : cos t < 1 := by
    rw [← cos_zero]
    exact strictAntiOn_cos ⟨le_refl _, pi_pos.le⟩ ⟨h₁.le, h₂⟩ h₁
  have cHalf := unique (niven deg ⟨_, hc⟩)
    (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], small⟩)
    (lt pos (by linarith [pi_pos]))
  have sHalf := unique (niven_sin deg ⟨_, hs⟩)
    (sin_pos_of_pos_of_lt_pi pos (by linarith [pi_pos]))
    (by rw [← cos_pi_div_two_sub]; exact lt (by linarith) (by linarith [pi_pos]))
  have identity := sin_sq_add_cos_sq A
  rw [sHalf, cHalf] at identity
  norm_num at identity

public theorem solution {a b c area : ℚ} {A B C : ℝ}
    (angles : A + B + C = π) (ha : RationalAngle a b c area A)
    (hb : RationalAngle b c a area B) (hc : RationalAngle c a b area C) : False := by
  linarith [pi_pos, not_acute ha, not_acute hb, not_acute hc]

end Bariz.Turkey.MO2006.P6
