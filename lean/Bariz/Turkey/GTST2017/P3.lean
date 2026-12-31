module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Turkey EGMO Team Selection Test 2017, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1455795p8375109)

## Restatement

Let $x,y,z$ be positive real numbers such that
$$
\frac{xy}{z}+\frac{yz}{x}+\frac{zx}{y}\le3.
$$
Prove that
$$
\frac{x^2}{y^3}+\frac{y^2}{z^3}+\frac{z^2}{x^3}
\ge \frac{x}{y}+\frac{y}{z}+\frac{z}{x}.
$$

## Solution

Adding $\dfrac{xy}{z}+\dfrac{xz}{y}\ge2x$ and its cyclic versions gives
$$
x+y+z\le\frac{xy}{z}+\frac{yz}{x}+\frac{zx}{y}\le3.
$$
By AM–GM, $\dfrac{x}{y}+\dfrac{y}{z}+\dfrac{z}{x}\ge3$.
Hence, applying AM–GM once more, we get
$$
\sum_{\rm cyc}\frac{x^2}{y^3}
\ge 2\sum_{\rm cyc}\frac{x}{y}-(x+y+z)
\ge \sum_{\rm cyc}\frac{x}{y}.
$$
Equality holds for $x=y=z=1$. $\square$
-/

namespace Bariz.Turkey.GTST2017.P3

private lemma pair {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    2 * x ≤ x * y / z + z * x / y := by
  field_simp
  linarith [sq_nonneg (y - z)]

private lemma ratio {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    2 * x - x * y ≤ x / y := by
  field_simp
  linarith [sq_nonneg (y - 1)]

private lemma term {x y : ℝ} (hy : 0 < y) : 2 * (x / y) ≤ x ^ 2 / y ^ 3 + y := by
  field_simp
  linarith [sq_nonneg (x - y ^ 2)]

public theorem solution {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : x * y / z + y * z / x + z * x / y ≤ 3) :
    x / y + y / z + z / x ≤ x ^ 2 / y ^ 3 + y ^ 2 / z ^ 3 + z ^ 2 / x ^ 3 := by
  have sum : x + y + z ≤ 3 := by
    linarith [pair hx hy hz, pair hy hz hx, pair hz hx hy]
  have products : x * y + y * z + z * x ≤ x + y + z := by
    have bound := mul_le_mul_of_nonneg_left sum (add_pos (add_pos hx hy) hz).le
    linarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]
  have ratios : x + y + z ≤ x / y + y / z + z / x := by
    linarith [ratio hx hy, ratio hy hz, ratio hz hx]
  linarith [term (x := x) hy, term (x := y) hz, term (x := z) hx]

end Bariz.Turkey.GTST2017.P3
