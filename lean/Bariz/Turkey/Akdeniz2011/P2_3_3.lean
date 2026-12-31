module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Akdeniz University Mathematical Olympiad 2011, High Schools 2 and 3, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1191392p5812701)

## Restatement

Let $a,b,c$ be positive real numbers with $a+b+c=3$.
Prove that the minimum of
$$
\frac{\sqrt a+\sqrt b+\sqrt c}{ab+bc+ca}
+\frac1{1+2\sqrt{ab}}+\frac1{1+2\sqrt{bc}}+\frac1{1+2\sqrt{ca}}
$$
is $2$.

## Solution

Write $s=\sqrt a+\sqrt b+\sqrt c$. Then $s\le3$ by Cauchy–Schwarz.
Also $ab+bc+ca\le(a+b+c)^2/3=3$.

The last three denominators add up to
$$
3+2(\sqrt{ab}+\sqrt{bc}+\sqrt{ca})=s^2.
$$
Thus by Cauchy–Schwarz the expression is at least
$$
\frac{s}{3}+\frac9{s^2}
=2+\frac{(3-s)(9-s^2+3s)}{3s^2}\ge2.
$$
Equality holds for $a=b=c=1$. $\square$
-/

namespace Bariz.Turkey.Akdeniz2011.P2_3_3

@[expose] public noncomputable def expression (a b c : ℝ) :=
  (√a + √b + √c) / (a * b + b * c + c * a) +
    1 / (1 + 2 * √(a * b)) + 1 / (1 + 2 * √(b * c)) + 1 / (1 + 2 * √(c * a))

private lemma reciprocal {x : ℝ} (hx : 0 < x) (t : ℝ) : 2 * t - x * t ^ 2 ≤ 1 / x := by
  rw [le_div_iff₀ hx]
  linarith [sq_nonneg (1 - x * t)]

private lemma cauchy {x y z s : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hs : 0 < s) (eq : x + y + z = s ^ 2) : 9 / s ^ 2 ≤ 1 / x + 1 / y + 1 / z := by
  let t := 3 / s ^ 2
  have e : (x + y + z) * t ^ 2 = 3 * t := by
    rw [eq, sq t, ← mul_assoc, show s ^ 2 * t = 3 from mul_div_cancel₀ _ (by positivity)]
  have est : 3 * t ≤ 1 / x + 1 / y + 1 / z := by
    linarith [reciprocal hx t, reciprocal hy t, reciprocal hz t]
  rwa [show (9 : ℝ) / s ^ 2 = 3 * t by unfold t; ring]

private lemma lower {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (sum : a + b + c = 3) : 2 ≤ expression a b c := by
  let s := √a + √b + √c
  have hs : 0 < s := by unfold s; positivity
  have sq : s ^ 2 ≤ 9 := by
    unfold s
    linarith [sq_nonneg (√a - √b), sq_nonneg (√b - √c), sq_nonneg (√c - √a),
      Real.sq_sqrt ha.le, Real.sq_sqrt hb.le, Real.sq_sqrt hc.le]
  have denom : a * b + b * c + c * a ≤ 3 := by
    linarith [congrArg (· ^ 2) sum, sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
  have first := div_le_div_of_nonneg_left hs.le (by positivity) denom
  have rest : 9 / s ^ 2 ≤ 1 / (1 + 2 * √(a * b)) + 1 / (1 + 2 * √(b * c)) +
      1 / (1 + 2 * √(c * a)) := by
    apply cauchy (by positivity) (by positivity) (by positivity) hs
    rw [Real.sqrt_mul ha.le, Real.sqrt_mul hb.le, Real.sqrt_mul hc.le]
    unfold s
    linarith [Real.sq_sqrt ha.le, Real.sq_sqrt hb.le, Real.sq_sqrt hc.le]
  have bound : 2 ≤ s / 3 + 9 / s ^ 2 := by
    have small : 0 ≤ 3 - s := by nlinarith
    have pos : 0 ≤ 9 - s ^ 2 + 3 * s := by linarith
    field_simp
    linarith [mul_nonneg small pos]
  unfold expression
  rw [add_assoc, add_assoc, ← add_assoc (1 / (1 + 2 * √(a * b)))]
  exact bound.trans (add_le_add first rest)

public theorem solution :
    IsLeast {s | ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a + b + c = 3 ∧
      expression a b c = s} 2 := by
  constructor
  · exact ⟨1, 1, 1, by norm_num [expression]⟩
  · rintro s ⟨a, b, c, ha, hb, hc, sum, rfl⟩
    exact lower ha hb hc sum

end Bariz.Turkey.Akdeniz2011.P2_3_3
