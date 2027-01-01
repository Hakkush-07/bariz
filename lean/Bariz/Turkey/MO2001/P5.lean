module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Mathematical Olympiad 2001, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h434845p2453880)

## Restatement

Two distinct, nonperpendicular lines through $A$ are given, and
$F\ne A$ is fixed on the first line. As $G\ne A$ varies on the second
line, let $P_G$ be the intersection of the tangents at $F,G$ to the
circumcircle of $AFG$. Find the locus of $P_G$.

## Solution

Let $E$ be the intersection of the second line with the perpendicular
bisector of $AF$. The locus is the line through $E$ parallel to $AF$,
with $E$ itself removed.

Take $A=(0,0)$, $F=(2,0)$ and $G=(g,mg)$ with $m,g\ne0$.
The circumcenter is $(1,t)$, where $g(1+m^2)=2(1+mt)$.
The tangents meet at $(x,y)$ satisfying
$$
x-ty=2,\qquad (g-1)x+(mg-t)y=g(1+mt).
$$
Solving gives $y=m$ and $x=1+g(1+m^2)/2$.
As $g$ takes all nonzero real values, $x$ takes all real values
except $1$, proving the claim since $E=(1,m)$. $\square$
-/

namespace Bariz.Turkey.MO2001.P5

@[expose] public def Locus (m : ℝ) : Set (ℝ × ℝ) :=
  {P | ∃ g t : ℝ, g ≠ 0 ∧ g * (1 + m ^ 2) = 2 * (1 + m * t) ∧
    P.1 - t * P.2 = 2 ∧ (g - 1) * P.1 + (m * g - t) * P.2 = g * (1 + m * t)}

public theorem solution {m : ℝ} (hm : m ≠ 0) :
    Locus m = {P | P.2 = m ∧ P.1 ≠ 1} := by
  ext ⟨x,y⟩
  dsimp [Locus]
  have pos : 0 < 1 + m ^ 2 := by positivity
  constructor
  · rintro ⟨g, t, hg, h, f, p⟩
    have ey : y = m := by
      have pos' : 0 < (g - 2) ^ 2 + (g * m) ^ 2 := by positivity
      have nz : m * g + (g - 2) * t ≠ 0 := by
        intro z
        apply pos'.ne'
        linear_combination (g - 2) * h + 2 * m * z
      apply mul_left_cancel₀ nz
      linear_combination p - (g - 1) * f - h
    subst y
    exact ⟨rfl, by
      intro e
      apply mul_ne_zero hg pos.ne'
      linear_combination h + 2 * e - 2 * f⟩
  · rintro ⟨ey, ne⟩
    subst y
    let g := 2 * (x - 1) / (1 + m ^ 2)
    let t := (x - 2) / m
    have eg : g * (1 + m ^ 2) = 2 * (x - 1) := div_mul_cancel₀ _ pos.ne'
    have et : t * m = x - 2 := div_mul_cancel₀ _ hm
    refine ⟨g, t, ?_, ?_, ?_, ?_⟩
    · intro z
      rw [z, zero_mul] at eg
      exact ne (by linarith)
    · linear_combination eg - 2 * et
    · linarith
    · linear_combination eg - (g + 1) * et

end Bariz.Turkey.MO2001.P5
