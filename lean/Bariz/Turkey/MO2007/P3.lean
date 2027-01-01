module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Turkey Mathematical Olympiad 2007, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h433618p2450205)

## Restatement

Let $a,b,c$ be positive real numbers with $a+b+c=3$. Prove that
$$
\frac{a^2+3b^2}{ab^2(4-ab)}+\frac{b^2+3c^2}{bc^2(4-bc)}
+\frac{c^2+3a^2}{ca^2(4-ca)}\ge4.
$$

## Solution

Put $t=\sqrt{ab}$, so $2t\le a+b<3$. Since
$a^2+3b^2\ge2b(a+b)$, we have
$$
\frac{a^2+3b^2}{ab^2(4-ab)}
\ge\frac{2(a+b)}{ab(4-ab)}\ge\frac4{t(4-t^2)}.
$$
Now $u=t(4-t^2)\le t+2$, since $t^3-3t+2=(t-1)^2(t+2)$.
From $(u-3)^2\ge0$ we get
$$
\frac4u\ge\frac{4(6-u)}9\ge\frac{16-2(a+b)}9.
$$
Adding the three cyclic estimates proves the result. $\square$
-/

namespace Bariz.Turkey.MO2007.P3

private lemma lower {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a + b < 3) :
    (16 - 2 * (a + b)) / 9 ≤ (a ^ 2 + 3 * b ^ 2) / (a * b ^ 2 * (4 - a * b)) := by
  let t := √(a * b)
  have ht : 0 < t := Real.sqrt_pos.mpr (mul_pos ha hb)
  have eq : t ^ 2 = a * b := Real.sq_sqrt (mul_pos ha hb).le
  have sum : 2 * t ≤ a + b := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    linarith only [eq, sq_nonneg (a - b)]
  have hd : 0 < 4 - a * b := by nlinarith only [h, sum, ht, eq]
  let u := t * (4 - a * b)
  have hu : 0 < u := mul_pos ht hd
  have ub : u ≤ t + 2 := by
    unfold u
    rw [← eq]
    linarith only [mul_nonneg (sq_nonneg (t - 1)) (show 0 ≤ t + 2 by positivity)]
  calc
    _ ≤ 4 * (6 - u) / 9 := by linarith
    _ ≤ 4 / u := by
      rw [le_div_iff₀ hu]
      linarith only [sq_nonneg (u - 3)]
    _ ≤ 2 * (a + b) / (a * b * (4 - a * b)) := by
      unfold u
      field_simp
      linarith only [eq, mul_le_mul_of_nonneg_left sum ht.le]
    _ ≤ _ := by
      field_simp
      linarith only [sq_nonneg (a - b)]

public theorem solution {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : a + b + c = 3) :
    4 ≤ (a ^ 2 + 3 * b ^ 2) / (a * b ^ 2 * (4 - a * b)) +
      (b ^ 2 + 3 * c ^ 2) / (b * c ^ 2 * (4 - b * c)) +
      (c ^ 2 + 3 * a ^ 2) / (c * a ^ 2 * (4 - c * a)) := by
  linarith [lower ha hb (by linarith), lower hb hc (by linarith), lower hc ha (by linarith)]

end Bariz.Turkey.MO2007.P3
