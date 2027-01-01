module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Mathematical Olympiad 2000, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h434186p2452293)

## Restatement

Two rays forming an angle at $A$ and a number $a>0$ are given.
Consider all circles through $A$ that meet the two rays again at
$B,C$ with $AB+AC=a$. Prove that all these circles pass through
a fixed point other than $A$.

## Solution

Use the internal angle bisector as the positive horizontal axis and
$A$ as the origin. Write the unit directions of the rays as
$(u,v)$ and $(u,-v)$, where $u>0$. A circle through $A$ has equation
$x^2+y^2=px+qy$. Substituting the two points gives
$$
AB=pu+qv,\qquad AC=pu-qv.
$$
Hence $p=a/(2u)$, so every circle contains the fixed point
$(a/(2u),0)$, which is distinct from $A$. $\square$
-/

namespace Bariz.Turkey.MO2000.P5

@[expose] public def circle (p q x y : ℝ) := x ^ 2 + y ^ 2 = p * x + q * y

public theorem solution {a u v : ℝ} (ha : 0 < a) (hu : 0 < u) (unit : u ^ 2 + v ^ 2 = 1) :
    ∃ x : ℝ, 0 < x ∧ ∀ b c p q : ℝ, 0 < b → 0 < c → b + c = a →
      circle p q (b * u) (b * v) → circle p q (c * u) (-(c * v)) → circle p q x 0 := by
  refine ⟨a / (2 * u), by positivity, ?_⟩
  intro b c p q hb hc h onB onC
  unfold circle at *
  have eb : b = p * u + q * v := by
    apply mul_left_cancel₀ hb.ne'
    linear_combination onB - b ^ 2 * unit
  have ec : c = p * u - q * v := by
    apply mul_left_cancel₀ hc.ne'
    linear_combination onC - c ^ 2 * unit
  have ep : a / (2 * u) = p := (div_eq_iff (by positivity)).mpr (by linarith)
  rw [ep]
  ring

end Bariz.Turkey.MO2000.P5
