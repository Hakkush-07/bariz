module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Turkey Team Selection Test 2010, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h364702p2004364)

## Restatement

Prove that for all positive real numbers $a,b,c$,
$$
\sum_{\rm cyc}\sqrt[4]{\frac{(a^2+b^2)(a^2-ab+b^2)}{2}}
\le\frac23(a^2+b^2+c^2)\left(\frac1{a+b}+\frac1{b+c}+\frac1{c+a}\right).
$$

## Solution

Put $p=a^2+b^2+c^2$, $q=ab+bc+ca$ and $s=a+b+c$. Let the sum on the
left be $L$. By AM–GM,
$$
\sqrt{\frac{(a^2+b^2)(a^2-ab+b^2)}2}\le\frac{3(a^2+b^2)-2ab}4.
$$
Thus Cauchy–Schwarz gives $L^2\le(9p-3q)/2$. Since $s^2=p+2q$,
$$
18p^2-(9p-3q)s^2=3(p-q)(3p-2q)\ge0.
$$
It follows that $L\le3p/s$. Finally,
$\sum_{\rm cyc}1/(a+b)\ge9/(2s)$ by Cauchy–Schwarz, which proves
the desired inequality. $\square$
-/

namespace Bariz.Turkey.TST2010.P2

noncomputable section

@[expose] public def term (a b : ℝ) := √(√((a ^ 2 + b ^ 2) * (a ^ 2 - a * b + b ^ 2) / 2))

private lemma estimate (a b : ℝ) : (term a b) ^ 2 ≤ (3 * (a ^ 2 + b ^ 2) - 2 * a * b) / 4 := by
  unfold term
  rw [Real.sq_sqrt (by positivity)]
  apply Real.sqrt_le_iff.mpr
  constructor
  · nlinarith [sq_nonneg (a - b)]
  · linarith only [sq_nonneg (a ^ 2 + b ^ 2 - 2 * a * b)]

private lemma reciprocal {x : ℝ} (hx : 0 < x) (s : ℝ) :
    12 * s - 9 * x ≤ 4 * s ^ 2 * (1 / x) := by
  rw [← mul_div_assoc, le_div_iff₀ hx]
  linarith only [sq_nonneg (2 * s - 3 * x)]

public theorem solution {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    term a b + term b c + term c a ≤
      2 / 3 * (a ^ 2 + b ^ 2 + c ^ 2) * (1 / (a + b) + 1 / (b + c) + 1 / (c + a)) := by
  let p := a ^ 2 + b ^ 2 + c ^ 2
  let q := a * b + b * c + c * a
  let s := a + b + c
  have hp : 0 < p := by unfold p; positivity
  have hs : 0 < s := by unfold s; positivity
  have pq : q ≤ p := by
    unfold p q
    linarith only [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
  have left : (term a b + term b c + term c a) ^ 2 ≤ (9 * p - 3 * q) / 2 := by
    unfold p q
    linarith only [estimate a b, estimate b c, estimate c a,
      sq_nonneg (term a b - term b c), sq_nonneg (term b c - term c a),
      sq_nonneg (term c a - term a b)]
  have right : 9 / (2 * s) ≤ 1 / (a + b) + 1 / (b + c) + 1 / (c + a) := by
    rw [div_le_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ hs
    have u := reciprocal (add_pos ha hb) s
    have v := reciprocal (add_pos hb hc) s
    have w := reciprocal (add_pos hc ha) s
    unfold s at u v w ⊢
    linarith only [u, v, w]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left right (show 0 ≤ 2 / 3 * p by positivity))
  apply le_of_sq_le_sq _ (by positivity)
  refine left.trans ?_
  have h := mul_nonneg (sub_nonneg.mpr pq) (show 0 ≤ 3 * p - 2 * q by linarith)
  have id : s ^ 2 = p + 2 * q := by unfold s p q; ring
  rw [show 2 / 3 * p * (9 / (2 * s)) = 3 * p / s by field_simp; ring, div_pow,
    le_div_iff₀ (by positivity), id]
  linarith only [h]

end

end Bariz.Turkey.TST2010.P2
