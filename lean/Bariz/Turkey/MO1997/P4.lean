module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey Mathematical Olympiad 1997, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h433826p2451068)

## Restatement

For a given real number $e>0$, find the least real number $f(e)$ for which
$$
a^3+b^3+c^3+d^3\le e^2(a^2+b^2+c^2+d^2)+f(e)(a^4+b^4+c^4+d^4)
$$
holds for all real numbers $a,b,c,d$.

## Solution

For every real $x$,
$$
e^2x^2+\frac{x^4}{4e^2}-x^3=\frac{x^2(x-2e^2)^2}{4e^2}\ge0.
$$
Adding four copies proves that $1/(4e^2)$ works. Setting $a=2e^2$ and
$b=c=d=0$ gives equality, so the coefficient cannot be decreased. $\square$
-/

namespace Bariz.Turkey.MO1997.P4

public theorem solution {e : ℝ} (he : 0 < e) :
    IsLeast {k : ℝ | ∀ a b c d : ℝ, a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3 ≤
      e ^ 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) +
        k * (a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4)} (1 / (4 * e ^ 2)) := by
  have eq : 1 / (4 * e ^ 2) * (4 * e ^ 2) = 1 :=
    div_mul_cancel₀ _ (by positivity)
  have one (x : ℝ) : x ^ 3 ≤ e ^ 2 * x ^ 2 + 1 / (4 * e ^ 2) * x ^ 4 := by
    apply le_of_mul_le_mul_left _ (show 0 < 4 * e ^ 2 by positivity)
    linarith only [sq_nonneg (x * (x - 2 * e ^ 2)), congrArg (· * x ^ 4) eq]
  constructor
  · intro a b c d
    linarith only [one a, one b, one c, one d]
  · intro k hk
    apply (div_le_iff₀ (by positivity : 0 < 4 * e ^ 2)).mpr
    apply le_of_mul_le_mul_left _ (show 0 < 4 * e ^ 6 by positivity)
    linarith only [hk (2 * e ^ 2) 0 0 0]

end Bariz.Turkey.MO1997.P4
