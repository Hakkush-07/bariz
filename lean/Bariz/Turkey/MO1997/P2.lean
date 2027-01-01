module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Mathematical Olympiad 1997, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h433823p2451058)

## Restatement

Let $F$ lie inside a convex pentagon $ABCDE$. Let $a_1,\ldots,a_5$
be its distances from lines $AB,BC,CD,DE,EA$, respectively. On the five
internal angle bisectors choose $F_1,\ldots,F_5$ with $AF_1=AF$,
$BF_2=BF$, $CF_3=CF$, $DF_4=DF$ and $EF_5=EF$. Write $b_1,\ldots,b_5$
for the distances from these points to lines $EA,AB,BC,CD,DE$, respectively.
Prove that $\sum a_i\le\sum b_i$.

## Solution

At $A$ use the internal bisector as horizontal axis and put
$F=(x,y)$, $F_1=(r,0)$. Then $x^2+y^2=r^2$ and $x\le r$.
If $s,c$ are the sine and cosine of half the angle at $A$, the
two distances of $F$ from the incident sides are $sx+cy$ and
$sx-cy$, since $F$ is inside the angle. Hence
$$
a_5+a_1=2sx\le 2sr=2b_1.
$$
Summing over the five vertices counts each $a_i$ twice, proving the
inequality. $\square$
-/

namespace Bariz.Turkey.MO1997.P2

@[expose] public def vertex (a a' b : ℝ) :=
  ∃ x y r s c : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ x ^ 2 + y ^ 2 = r ^ 2 ∧
    a = s * x + c * y ∧ a' = s * x - c * y ∧ b = s * r

private lemma pair {a a' b : ℝ} (h : vertex a a' b) : a + a' ≤ 2 * b := by
  obtain ⟨x, y, r, s, c, hr, hs, eq, rfl, rfl, rfl⟩ := h
  have le : x ≤ r := by nlinarith [sq_nonneg y]
  linarith [mul_le_mul_of_nonneg_left le hs]

public theorem solution {a₁ a₂ a₃ a₄ a₅ b₁ b₂ b₃ b₄ b₅ : ℝ} (a : vertex a₅ a₁ b₁)
    (b : vertex a₁ a₂ b₂) (c : vertex a₂ a₃ b₃) (d : vertex a₃ a₄ b₄)
    (e : vertex a₄ a₅ b₅) :
    a₁ + a₂ + a₃ + a₄ + a₅ ≤ b₁ + b₂ + b₃ + b₄ + b₅ := by
  linarith only [pair a, pair b, pair c, pair d, pair e]

end Bariz.Turkey.MO1997.P2
