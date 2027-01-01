module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Turkey Mathematical Olympiad 2008, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h242837p1335989)

## Restatement

Let $a,b,c$ be positive real numbers with $a+b+c=1$. Prove that
$$
\frac{a^2b^2}{c^3(a^2-ab+b^2)}+\frac{b^2c^2}{a^3(b^2-bc+c^2)}
+\frac{c^2a^2}{b^3(c^2-ca+a^2)}\ge\frac3{ab+bc+ca}.
$$

## Solution

Put $x=ab$, $y=bc$, $z=ca$ and $s=x+y+z$. Multiplying by $abc$,
we wish to prove
$$
\sum_{\rm cyc}\frac{x^3}{y^2-yz+z^2}\ge\frac{3abc}{s}.
$$
We will show that the left side is at least $s$. This suffices since
$s^2\ge3(xy+yz+zx)=3abc$.

Put $T=x^3+y^3+z^3$. Adding $2s$ to the left side and using
Cauchy–Schwarz gives
$$
\sum_{\rm cyc}\frac{T}{y^2-yz+z^2}
\ge\frac{9T}{\sum_{\rm cyc}(y^2-yz+z^2)}\ge3s.
$$
For the last inequality, the difference
$3T-s\sum_{\rm cyc}(y^2-yz+z^2)$ is Schur's expression
$\sum_{\rm cyc}x(x-y)(x-z)$. Taking $z$ to be the smallest variable,
this equals $(x-y)^2(x+y-z)+z(x-z)(y-z)\ge0$. $\square$
-/

namespace Bariz.Turkey.MO2008.P3

private lemma schur {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    (x + y + z) * ((y ^ 2 - y * z + z ^ 2) + (z ^ 2 - z * x + x ^ 2) +
      (x ^ 2 - x * y + y ^ 2)) ≤ 3 * (x ^ 3 + y ^ 3 + z ^ 3) := by
  have aux {a b c : ℝ} (hc : 0 < c) (ca : c ≤ a) (cb : c ≤ b) :
      0 ≤ (a - b) ^ 2 * (a + b - c) + c * (a - c) * (b - c) :=
    add_nonneg (mul_nonneg (sq_nonneg _) (by linarith))
      (mul_nonneg (mul_nonneg hc.le (sub_nonneg.mpr ca)) (sub_nonneg.mpr cb))
  rcases le_total x y with xy | yx
  · rcases le_total x z with xz | zx
    · linarith only [aux hx xy xz]
    · linarith only [aux hz zx (zx.trans xy)]
  · rcases le_total y z with yz | zy
    · linarith only [aux hy yx yz]
    · linarith only [aux hz zy (zy.trans yx)]

private lemma pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < x ^ 2 - x * y + y ^ 2 := by
  linarith only [sq_nonneg (x - y), mul_pos hx hy]

private lemma term {x y z T : ℝ} (hy : 0 < y) (hz : 0 < z)
    (h : T = x ^ 3 + y ^ 3 + z ^ 3) (s : ℝ) :
    2 * s * T - s ^ 2 * (y ^ 2 - y * z + z ^ 2) ≤
      T * (x ^ 3 / (y ^ 2 - y * z + z ^ 2) + y + z) := by
  have := pos hy hz
  subst T
  generalize hd : y ^ 2 - y * z + z ^ 2 = d at *
  field_simp
  subst d
  linarith only [sq_nonneg (x ^ 3 + y ^ 3 + z ^ 3 - s * (y ^ 2 - y * z + z ^ 2))]

private lemma bound {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    x + y + z ≤ x ^ 3 / (y ^ 2 - y * z + z ^ 2) + y ^ 3 / (z ^ 2 - z * x + x ^ 2) +
      z ^ 3 / (x ^ 2 - x * y + y ^ 2) := by
  let T := x ^ 3 + y ^ 3 + z ^ 3
  let s := x + y + z
  have h := mul_le_mul_of_nonneg_left (schur hx hy hz) (show 0 ≤ s by unfold s; positivity)
  apply le_of_mul_le_mul_left _ (show 0 < T by unfold T; positivity)
  have a := term (x := x) (T := T) hy hz rfl s
  have b := term (x := y) (T := T) hz hx (by unfold T; ring) s
  have c := term (x := z) (T := T) hx hy (by unfold T; ring) s
  unfold s T at *
  linarith only [a, b, c, h]

private lemma convert_term {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (a * b) ^ 3 / ((b * c) ^ 2 - b * c * (c * a) + (c * a) ^ 2) =
      a * b * c * (a ^ 2 * b ^ 2 / (c ^ 3 * (a ^ 2 - a * b + b ^ 2))) := by
  have := pos ha hb
  have := pos (mul_pos hb hc) (mul_pos hc ha)
  field_simp
  ring

public theorem solution {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : a + b + c = 1) :
    3 / (a * b + b * c + c * a) ≤ a ^ 2 * b ^ 2 / (c ^ 3 * (a ^ 2 - a * b + b ^ 2)) +
      b ^ 2 * c ^ 2 / (a ^ 3 * (b ^ 2 - b * c + c ^ 2)) +
      c ^ 2 * a ^ 2 / (b ^ 3 * (c ^ 2 - c * a + a ^ 2)) := by
  apply le_of_mul_le_mul_left _ (show 0 < a * b * c by positivity)
  have H := bound (mul_pos ha hb) (mul_pos hb hc) (mul_pos hc ha)
  rw [convert_term ha hb hc, convert_term hb hc ha, convert_term hc ha hb,
    show b * c * a = a * b * c by ring, show c * a * b = a * b * c by ring] at H
  rw [mul_add, mul_add]
  refine le_trans ?_ H
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  have p := congrArg (fun t => a * b * c * t) h
  linarith only [p, sq_nonneg (a * b - b * c), sq_nonneg (b * c - c * a),
    sq_nonneg (c * a - a * b)]

end Bariz.Turkey.MO2008.P3
