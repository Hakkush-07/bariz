module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Turkey Mathematical Olympiad 2011, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h450537p2534614)

## Restatement

Let $x,y,z$ be positive real numbers with $xyz=1$. Prove that
$$
\frac1{x+y^{20}+z^{11}}+\frac1{y+z^{20}+x^{11}}
+\frac1{z+x^{20}+y^{11}}\le1.
$$

## Solution

Put $S=x^7+y^7+z^7$. By Cauchy–Schwarz,
$$
\frac{S^2}{x+y^{20}+z^{11}}\le x^{13}+y^{-6}+z^3.
$$

If $u,v,w>0$ and $uvw=1$, then for any positive integer $k$ we have
$$
\sum_{\rm cyc}u^{k+1}-\sum_{\rm cyc}u^k
=\sum_{\rm cyc}(u-1)(u^k-1)+u+v+w-3\ge0
$$
by AM–GM. In particular,
$$
\sum_{\rm cyc}x^{13}\le\sum_{\rm cyc}x^{14},\qquad
\sum_{\rm cyc}y^{-6}=\sum_{\rm cyc}(xz)^6\le\sum_{\rm cyc}(xz)^7.
$$
Also $2x^3=2(xy)^3(xz)^3\le(xy)^6+(xz)^6$. Hence the sum of the
three Cauchy–Schwarz bounds is at most
$$
\sum_{\rm cyc}x^{14}+2\sum_{\rm cyc}(xz)^7=S^2,
$$
as desired. $\square$
-/

namespace Bariz.Turkey.MO2011.P3

private lemma increasing {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : x * y * z = 1) (k : ℕ) :
    x ^ k + y ^ k + z ^ k ≤ x ^ (k + 1) + y ^ (k + 1) + z ^ (k + 1) := by
  have amgm : 3 ≤ x + y + z := by
    have aux : 0 ≤ (x - y) ^ 2 * (x + y + 7 * z) +
        (y - z) ^ 2 * (y + z + 7 * x) + (z - x) ^ 2 * (z + x + 7 * y) := by positivity
    by_contra! lt
    have := pow_lt_pow_left₀ lt (by positivity) (by decide : 3 ≠ 0)
    linarith only [this, h, aux]
  have term {t : ℝ} (ht : 0 < t) : 0 ≤ (t - 1) * (t ^ k - 1) := by
    rcases le_total 1 t with le | le
    · exact mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr (one_le_pow₀ le))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr le)
        (sub_nonpos.mpr (pow_le_one₀ ht.le le))
  simp only [pow_succ]
  linarith only [amgm, term hx, term hy, term hz]

private lemma cross {a b p q u v : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hp : a * p = u ^ 2) (hq : b * q = v ^ 2) :
    2 * u * v ≤ a * q + b * p := by
  apply le_of_mul_le_mul_left _ (mul_pos ha hb)
  calc
    a * b * (2 * u * v) ≤ a ^ 2 * v ^ 2 + b ^ 2 * u ^ 2 := by
      linarith only [sq_nonneg (a * v - b * u)]
    _ = a * b * (a * q + b * p) := by rw [← hp, ← hq]; ring

private lemma cauchy {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : x * y * z = 1) :
    (x ^ 7 + y ^ 7 + z ^ 7) ^ 2 * (1 / (x + y ^ 20 + z ^ 11)) ≤
      x ^ 13 + (x * z) ^ 6 + z ^ 3 := by
  have a : x * x ^ 13 = (x ^ 7) ^ 2 := by ring
  have b : y ^ 20 * (x * z) ^ 6 = (y ^ 7) ^ 2 := by
    calc
      _ = (y ^ 7) ^ 2 * (x * y * z) ^ 6 := by ring
      _ = _ := by rw [h, one_pow, mul_one]
  have c : z ^ 11 * z ^ 3 = (z ^ 7) ^ 2 := by ring
  have py := pow_pos hy 20
  have pz := pow_pos hz 11
  rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
  linarith only [a, b, c, cross hx py a b, cross py pz b c, cross pz hx c a]

private lemma cubes {x y z : ℝ} (h : x * y * z = 1) :
    2 * x ^ 3 ≤ (x * y) ^ 6 + (x * z) ^ 6 := by
  have e : (x * y) ^ 3 * (x * z) ^ 3 = x ^ 3 := by
    rw [← mul_pow, show x * y * (x * z) = x * (x * y * z) by ring, h, mul_one]
  linarith only [e, sq_nonneg ((x * y) ^ 3 - (x * z) ^ 3)]

public theorem solution {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : x * y * z = 1) :
    1 / (x + y ^ 20 + z ^ 11) + 1 / (y + z ^ 20 + x ^ 11) +
      1 / (z + x ^ 20 + y ^ 11) ≤ 1 := by
  have h' : y * z * x = 1 := by rw [← h]; ring
  have h'' : z * x * y = 1 := by rw [← h]; ring
  have prod : x * y * (y * z) * (z * x) = 1 := by
    rw [show x * y * (y * z) * (z * x) = (x * y * z) ^ 2 by ring, h, one_pow]
  have pairs := increasing (mul_pos hx hy) (mul_pos hy hz) (mul_pos hz hx) prod 6
  have singles := increasing hx hy hz h 13
  norm_num only [Nat.reduceAdd] at pairs singles
  have total : (x ^ 13 + (x * z) ^ 6 + z ^ 3) + (y ^ 13 + (y * x) ^ 6 + x ^ 3) +
      (z ^ 13 + (z * y) ^ 6 + y ^ 3) ≤ (x ^ 7 + y ^ 7 + z ^ 7) ^ 2 := by
    linarith only [cubes h, cubes h', cubes h'', pairs, singles]
  have hi := cauchy hy hz hx h'
  have hj := cauchy hz hx hy h''
  rw [show y ^ 7 + z ^ 7 + x ^ 7 = x ^ 7 + y ^ 7 + z ^ 7 by ring] at hi
  rw [show z ^ 7 + x ^ 7 + y ^ 7 = x ^ 7 + y ^ 7 + z ^ 7 by ring] at hj
  apply le_of_mul_le_mul_left _ (show 0 < (x ^ 7 + y ^ 7 + z ^ 7) ^ 2 by positivity)
  rw [mul_add, mul_add, mul_one]
  exact (add_le_add (add_le_add (cauchy hx hy hz h) hi) hj).trans total

end Bariz.Turkey.MO2011.P3
