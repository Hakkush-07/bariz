module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey JBMO Team Selection Test 2013, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h536622p3082197)

## Restatement

Let $a,b,c$ be positive real numbers with $a+b+c=1$. Prove that
$$
\frac{a^4+5b^4}{a(a+2b)}+\frac{b^4+5c^4}{b(b+2c)}
+\frac{c^4+5a^4}{c(c+2a)}\ge1-ab-bc-ca.
$$

## Solution

Write $Q=a^2+b^2+c^2$ and $D=a(a+2b)$. We have
$$
9\frac{a^4+5b^4}{D}\ge6(a^2+5b^2)-6D,
$$
since after clearing the denominator the difference is
$(3a^2-D)^2+5(3b^2-D)^2$.

Summing cyclically and using $\sum_{\mathrm{cyc}}D=(a+b+c)^2\le3Q$,
we find that the left side is at least
$$
4Q-\frac23(a+b+c)^2\ge2Q.
$$
Finally $1-ab-bc-ca=Q+ab+bc+ca\le2Q$. Equality holds for
$a=b=c=1/3$. $\square$
-/

namespace Bariz.Turkey.JTST2013.P4

private lemma term {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    6 * (a ^ 2 + 5 * b ^ 2) - 6 * (a * (a + 2 * b)) ≤
      9 * ((a ^ 4 + 5 * b ^ 4) / (a * (a + 2 * b))) := by
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  linarith only [sq_nonneg (3 * a ^ 2 - a * (a + 2 * b)),
    sq_nonneg (3 * b ^ 2 - a * (a + 2 * b))]

private lemma spread (a b c : ℝ) : a * b + b * c + c * a ≤ a ^ 2 + b ^ 2 + c ^ 2 := by
  linarith only [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

public theorem homogeneous {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    2 * (a ^ 2 + b ^ 2 + c ^ 2) ≤ (a ^ 4 + 5 * b ^ 4) / (a * (a + 2 * b)) +
      (b ^ 4 + 5 * c ^ 4) / (b * (b + 2 * c)) + (c ^ 4 + 5 * a ^ 4) / (c * (c + 2 * a)) := by
  linarith only [term ha hb, term hb hc, term hc ha, spread a b c]

public theorem solution {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : a + b + c = 1) :
    1 - a * b - b * c - c * a ≤ (a ^ 4 + 5 * b ^ 4) / (a * (a + 2 * b)) +
      (b ^ 4 + 5 * c ^ 4) / (b * (b + 2 * c)) + (c ^ 4 + 5 * a ^ 4) / (c * (c + 2 * a)) := by
  refine le_trans ?_ (homogeneous ha hb hc)
  linarith only [spread a b c, congrArg (fun x => x ^ 2) h]

end Bariz.Turkey.JTST2013.P4
