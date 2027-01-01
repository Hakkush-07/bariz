module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Turkey Junior Mathematical Olympiad 1996, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h517006p2908444)

## Restatement

A bag contains $20$ balls, of which $a$ are red, $b$ are white and $c$
are black. Doubling the number of white balls decreases the probability
of drawing a red ball by $1/25$. Removing all red balls from the original
bag increases the probability of drawing a white ball by $1/16$.
Find $a,b,c$.

## Solution

Clearing denominators gives
$$
25ab=20(20+b),\qquad16ab=20(20-a).
$$
Eliminating $ab$ yields $16b=180-25a$. Substituting in the second
equation gives $25(a-4)^2=0$. Hence $(a,b,c)=(4,5,11)$, which indeed
works. $\square$
-/

namespace Bariz.Turkey.JMO1996.P1

public def Fits (a b c : ℕ) : Prop :=
  a + b + c = 20 ∧ a < 20 ∧
  (a : ℝ) / 20 - a / (20 + (b : ℝ)) = 1 / 25 ∧
  (b : ℝ) / (20 - (a : ℝ)) - b / 20 = 1 / 16

public theorem solution (a b c : ℕ) :
    Fits a b c ↔ a = 4 ∧ b = 5 ∧ c = 11 := by
  constructor
  · rintro ⟨tot, red, h, g⟩
    have ha : 0 < 20 - (a : ℝ) := sub_pos.mpr (by exact_mod_cast red)
    have hb : 0 < 20 + (b : ℝ) := by positivity
    field_simp at h g
    have eq : 16 * (b : ℝ) = 180 - 25 * (a : ℝ) := by linarith
    have ra : (a : ℝ) = 4 := by
      nlinarith [congrArg ((a : ℝ) * ·) eq]
    have wb : (b : ℝ) = 5 := by linarith
    have : a = 4 := by exact_mod_cast ra
    have : b = 5 := by exact_mod_cast wb
    omega
  · rintro ⟨rfl, rfl, rfl⟩
    norm_num [Fits]

end Bariz.Turkey.JMO1996.P1
