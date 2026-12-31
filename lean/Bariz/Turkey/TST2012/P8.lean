module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2012, Problem 8

[Problem on AoPS](https://artofproblemsolving.com/community/c6h471792p2641373)

## Restatement

Six distinct points $A,B,C,A',B',C'$ satisfy $AB=A'B'$, $BC=B'C'$
and $CA=C'A'$. Let $G$ be the centroid of triangle $ABC$. Let $A_1$
be a common point of the circle with diameter $AA'$ and the circle
with center $A'$ through $G$. Define $B_1,C_1$ similarly. Prove that
$$
AA_1^2+BB_1^2+CC_1^2\le AB^2+BC^2+CA^2.
$$

## Solution

Take $G$ as the origin and use lower-case letters for position vectors.
Then $a+b+c=0$. By the Pythagorean theorem,
$$
AA_1^2=AA'^2-A'G^2=|a|^2-2a\cdot a'.
$$
Adding cyclically and using $a+b+c=0$, we have
$$
3\big(AA_1^2+BB_1^2+CC_1^2\big)
=\sum_{\rm cyc}|a-b|^2-2\sum_{\rm cyc}(a-b)\cdot(a'-b').
$$
Now $|a-b|=|a'-b'|$, so the difference between the right and left
sides of the desired inequality is
$$
\frac13\sum_{\rm cyc}|(a-b)+(a'-b')|^2\ge0.
$$
$\square$
-/

namespace Bariz.Turkey.TST2012.P8

@[expose] public def sq (X : ℝ × ℝ) : ℝ := X.1 ^ 2 + X.2 ^ 2

/-- With G at the origin, the first circle is given by Thales' theorem. -/
@[expose] public def Intersection (X Y P : ℝ × ℝ) : Prop :=
  sq (X - Y) = sq (X - P) + sq (Y - P) ∧ sq (Y - P) = sq Y

private lemma nn (X : ℝ × ℝ) : 0 ≤ sq X := add_nonneg (sq_nonneg _) (sq_nonneg _)

public theorem solution {A B C A' B' C' A₁ B₁ C₁ : ℝ × ℝ}
    (centroid : A + B + C = 0)
    (ab : sq (A - B) = sq (A' - B')) (bc : sq (B - C) = sq (B' - C'))
    (ca : sq (C - A) = sq (C' - A'))
    (ha : Intersection A A' A₁) (hb : Intersection B B' B₁) (hc : Intersection C C' C₁) :
    sq (A - A₁) + sq (B - B₁) + sq (C - C₁) ≤ sq (A - B) + sq (B - C) + sq (C - A) := by
  have expand {X Y P : ℝ × ℝ} (h : Intersection X Y P) :
      sq (X - P) = sq (X - Y) - sq Y := by
    rw [h.1, h.2, add_sub_cancel_right]
  rw [expand ha, expand hb, expand hc]
  have eq :
      2 * (sq (A - B) + sq (B - C) + sq (C - A)) +
        (sq (A' - B') + sq (B' - C') + sq (C' - A')) -
        3 * (sq (A - A') - sq A' + (sq (B - B') - sq B') + (sq (C - C') - sq C')) =
      sq (A - B + (A' - B')) + sq (B - C + (B' - C')) + sq (C - A + (C' - A')) := by
    rw [eq_neg_of_add_eq_zero_right centroid]
    simp only [sq, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Prod.fst_neg, Prod.snd_neg]
    ring
  linarith only [eq, ab, bc, ca, nn (A - B + (A' - B')), nn (B - C + (B' - C')),
    nn (C - A + (C' - A'))]

end Bariz.Turkey.TST2012.P8
