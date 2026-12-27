module

public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Balkan Mathematical Olympiad Shortlist 2025, A6

Proposed by Hakan Karakuş. Also used as Azerbaijan IMO Team Selection Test 2026, Problem 6.
[Problem on AoPS](https://artofproblemsolving.com/community/c6h3827458p38044647) ·
[Author's solution](https://hakan-karakus.com/problems#2025-bmo-shortlist-a6)

Let $a,b,c$ be positive real numbers with
$$
a^2b+a^2c+b^2a+b^2c+c^2a+c^2b=1.
$$
Prove that
$$
\frac{ab+bc+ca}{1+2abc}\le\frac{(a+b+c)^2}{4}.
$$

## Solution

Write $T=ab(a+b)+bc(b+c)+ca(c+a)$. We use $T=1$ only at the end.

For any two triples of nonnegative reals $(a,b,c)$ and $(x,y,z)$, put
$u=\sqrt{2(ab+bc+ca)}$ and $v=\sqrt{2(xy+yz+zx)}$.
These fourth coordinates complete the squares
$$
a^2+b^2+c^2+u^2=(a+b+c)^2,\qquad x^2+y^2+z^2+v^2=(x+y+z)^2.
$$
Cauchy–Schwarz gives $ax+by+cz+uv\le(a+b+c)(x+y+z)$. Subtracting
$ax+by+cz$ and squaring the two nonnegative sides gives
$$
4(ab+bc+ca)(xy+yz+zx)\le\big((b+c)x+(c+a)y+(a+b)z\big)^2.
$$

To make the right side equal to $(a+b+c)^2$, choose
$$
x=\frac a{b+c},\qquad y=\frac b{c+a},\qquad z=\frac c{a+b}.
$$
Putting the three products over a common denominator gives
$$
xy+yz+zx=\frac{T}{(a+b)(b+c)(c+a)}=\frac{T}{T+2abc}.
$$
Hence $(ab+bc+ca)T/(T+2abc)\le (a+b+c)^2/4$ for all positive $a,b,c$.
Setting $T=1$ gives the required inequality.
-/

namespace Bariz.International.BMOShortlist2025.A6

variable {a b c x y z : ℝ}

/-- Add a fourth coordinate so that the length is exactly a+b+c. -/
noncomputable def fourth (a b c : ℝ) : ℝ := Real.sqrt (2 * (a * b + b * c + c * a))

lemma fourth_sq (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    fourth a b c ^ 2 = 2 * (a * b + b * c + c * a) :=
  Real.sq_sqrt (by positivity)

lemma length_four (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2 + fourth a b c ^ 2) = a + b + c := by
  rw [fourth_sq ha hb hc, ← Real.sqrt_sq (show 0 ≤ a + b + c by positivity)]
  congr 1
  ring

lemma cauchy_four (a b c u x y z v : ℝ) :
    a * x + b * y + c * z + u * v ≤
      Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2 + u ^ 2) *
      Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2 + v ^ 2) := by
  simpa [Fin.sum_univ_four] using
    Real.sum_mul_le_sqrt_mul_sqrt Finset.univ ![a, b, c, u] ![x, y, z, v]

/-- Cauchy–Schwarz for the two augmented triples, with the diagonal terms removed. -/
public theorem pair_products_le (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    4 * (a * b + b * c + c * a) * (x * y + y * z + z * x) ≤
      ((b + c) * x + (c + a) * y + (a + b) * z) ^ 2 := by
  have cs := cauchy_four a b c (fourth a b c) x y z (fourth x y z)
  rw [length_four ha hb hc, length_four hx hy hz] at cs
  calc
    _ = (fourth a b c * fourth x y z) ^ 2 := by
      rw [mul_pow, fourth_sq ha hb hc, fourth_sq hx hy hz]
      ring
    _ ≤ _ := by
      apply pow_le_pow_left₀ (by unfold fourth; positivity)
      linarith only [cs]

/-- Compute xy+yz+zx for x = a/(b+c), y = b/(c+a), z = c/(a+b). -/
lemma substitution (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    a / (b + c) * (b / (c + a)) + b / (c + a) * (c / (a + b)) +
      c / (a + b) * (a / (b + c)) =
    (a * b * (a + b) + b * c * (b + c) + c * a * (c + a)) /
      ((a + b) * (b + c) * (c + a)) := by
  field_simp

/-- The homogeneous inequality holds for all positive triples. -/
public theorem homogeneous (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (a * b + b * c + c * a) * (a * b * (a + b) + b * c * (b + c) + c * a * (c + a)) /
      ((a + b) * (b + c) * (c + a)) ≤ (a + b + c) ^ 2 / 4 := by
  have bound := pair_products_le ha.le hb.le hc.le
    (div_nonneg ha.le (add_pos hb hc).le)
    (div_nonneg hb.le (add_pos hc ha).le)
    (div_nonneg hc.le (add_pos ha hb).le)
  rw [substitution ha hb hc, mul_div_cancel₀ _ (add_pos hb hc).ne',
    mul_div_cancel₀ _ (add_pos hc ha).ne', mul_div_cancel₀ _ (add_pos ha hb).ne'] at bound
  rw [mul_div_assoc, le_div_iff₀' (by norm_num), ← mul_assoc]
  exact bound

public theorem solution (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : a ^ 2 * b + a ^ 2 * c + b ^ 2 * a + b ^ 2 * c + c ^ 2 * a + c ^ 2 * b = 1) :
    (a * b + b * c + c * a) / (1 + 2 * a * b * c) ≤ (a + b + c) ^ 2 / 4 := by
  have numerator : a * b * (a + b) + b * c * (b + c) + c * a * (c + a) = 1 := by
    rw [← h]
    ring
  have denominator : (a + b) * (b + c) * (c + a) = 1 + 2 * a * b * c := by
    rw [← numerator]
    ring
  simpa only [numerator, mul_one, denominator] using homogeneous ha hb hc

end Bariz.International.BMOShortlist2025.A6
