module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Turkey JBMO Team Selection Test 2013, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h536624p3082202)

## Restatement

Let $a,b,c,d$ be real numbers greater than $1$. Suppose that real numbers
$x,y$ satisfy
$$
a^x+b^y=(a^2+b^2)^x,\qquad c^x+d^y=2^y(cd)^{y/2}.
$$
Prove that $x<y$.

## Solution

Suppose $x\ge y$. By AM–GM and the second equation,
$$
2(cd)^{y/2}\le c^y+d^y\le c^x+d^y=2^y(cd)^{y/2}.
$$
Thus $y\ge1$, so $x\ge1$ as well.

Put $S=a^2+b^2$. Since $S>a+b$, both $a/S$ and $b/S$ are less than $1$.
The first equation now gives
$$
1=\frac{a^x+b^y}{S^x}\le\left(\frac aS\right)^x+
\left(\frac bS\right)^x\le\frac{a+b}{S}<1,
$$
a contradiction. $\square$
-/

namespace Bariz.Turkey.JTST2013.P5

private lemma amgm {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (y : ℝ) :
    2 * (c * d) ^ (y / 2) ≤ c ^ y + d ^ y := by
  have h : ((c * d) ^ (y / 2)) ^ 2 = c ^ y * d ^ y := by
    rw [sq, ← Real.rpow_add (mul_pos hc hd), add_halves, Real.mul_rpow hc.le hd.le]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, h]
  linarith only [sq_nonneg (c ^ y - d ^ y)]

private lemma small {a s x : ℝ} (ha : 0 < a) (hs : a ≤ s) (hx : 1 ≤ x) :
    a ^ x / s ^ x ≤ a / s := by
  have pos := ha.trans_le hs
  rw [← Real.div_rpow ha.le pos.le]
  exact Real.rpow_le_self_of_le_one (by positivity) ((div_le_one pos).mpr hs) hx

public theorem solution {a b c d x y : ℝ}
    (ha : 1 < a) (hb : 1 < b) (hc : 1 < c) (hd : 1 < d)
    (h : a ^ x + b ^ y = (a ^ 2 + b ^ 2) ^ x)
    (k : c ^ x + d ^ y = (2 : ℝ) ^ y * (c * d) ^ (y / 2)) : x < y := by
  by_contra! hyx
  have cp : 0 < c := by linarith
  have dp : 0 < d := by linarith
  have hy : 1 ≤ y := by
    have bound : 2 ≤ (2 : ℝ) ^ y := by
      apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos (mul_pos cp dp) (y / 2))
      rw [← k]
      exact (amgm cp dp y).trans (add_le_add_left (Real.rpow_le_rpow_of_exponent_le hc.le hyx) _)
    by_contra! low
    have := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) low
    rw [Real.rpow_one] at this
    exact this.not_ge bound
  let s := a ^ 2 + b ^ 2
  have large : a + b < s := by unfold s; nlinarith
  have hs : 0 < s := by linarith
  have pa := small (by linarith : 0 < a) (by linarith : a ≤ s) (hy.trans hyx)
  have pb := small (by linarith : 0 < b) (by linarith : b ≤ s) (hy.trans hyx)
  have impossible : (1 : ℝ) < 1 := calc
    1 = (a ^ x + b ^ y) / s ^ x := by rw [h]; exact (div_self (by positivity)).symm
    _ ≤ (a ^ x + b ^ x) / s ^ x := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact add_le_add_right (Real.rpow_le_rpow_of_exponent_le hb.le hyx) _
    _ ≤ (a + b) / s := by rw [add_div, add_div]; exact add_le_add pa pb
    _ < 1 := (div_lt_one hs).mpr large
  exact lt_irrefl _ impossible

end Bariz.Turkey.JTST2013.P5
