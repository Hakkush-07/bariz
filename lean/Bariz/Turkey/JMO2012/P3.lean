module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey Junior Mathematical Olympiad 2012, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h512070p2875068)

## Restatement

Let $a,b,c$ be positive real numbers such that $a^3+b^3+c^3=a^4+b^4+c^4$.
Prove that
$$
\frac{a}{a^2+b^3+c^3}+\frac{b}{a^3+b^2+c^3}+\frac{c}{a^3+b^3+c^2}\ge1.
$$

## Solution

Put $S=a^3+b^3+c^3$ and $A=a^2+b^3+c^3$, and define $B,C$ cyclically.
Observe that
$$
aA+bB+cC=(a+b+c)S+S-(a^4+b^4+c^4)=(a+b+c)S.
$$
Thus by Cauchy–Schwarz,
$$
\frac aA+\frac bB+\frac cC\ge\frac{(a+b+c)^2}{aA+bB+cC}=\frac{a+b+c}{S}.
$$
It remains to show that $a+b+c\ge S$. Indeed,
$$
a+b+c-S=\sum_{\mathrm{cyc}}(a-3a^3+2a^4)
=\sum_{\mathrm{cyc}}a(a-1)^2(2a+1)\ge0.
$$
Equality holds when $a=b=c=1$. $\square$
-/

namespace Bariz.Turkey.JMO2012.P3

private lemma term {a A : ℝ} (ha : 0 < a) (hA : 0 < A) (S : ℝ) :
    2 * a * S - a * A ≤ a / A * S ^ 2 := by
  rw [div_mul_eq_mul_div, le_div_iff₀ hA]
  linarith only [mul_nonneg ha.le (sq_nonneg (S - A))]

private lemma powers {a : ℝ} (ha : 0 < a) : 3 * a ^ 3 ≤ a + 2 * a ^ 4 := by
  have h : 0 ≤ a * (a - 1) ^ 2 * (2 * a + 1) := by positivity
  linarith only [h]

public theorem solution {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : a ^ 3 + b ^ 3 + c ^ 3 = a ^ 4 + b ^ 4 + c ^ 4) :
    1 ≤ a / (a ^ 2 + b ^ 3 + c ^ 3) + b / (a ^ 3 + b ^ 2 + c ^ 3) +
      c / (a ^ 3 + b ^ 3 + c ^ 2) := by
  let S := a ^ 3 + b ^ 3 + c ^ 3
  have hs : 0 < S := by unfold S; positivity
  have bound : S ≤ a + b + c := by
    unfold S
    linarith only [h, powers ha, powers hb, powers hc]
  have A := term (A := a ^ 2 + b ^ 3 + c ^ 3) ha (by positivity) S
  have B := term (A := a ^ 3 + b ^ 2 + c ^ 3) hb (by positivity) S
  have C := term (A := a ^ 3 + b ^ 3 + c ^ 2) hc (by positivity) S
  apply le_of_mul_le_mul_right _ (pow_pos hs 2)
  have scaled := mul_le_mul_of_nonneg_right bound hs.le
  unfold S at A B C scaled ⊢
  linarith only [A, B, C, h, scaled]

end Bariz.Turkey.JMO2012.P3
