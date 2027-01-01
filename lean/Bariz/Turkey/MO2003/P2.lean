module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Mathematical Olympiad 2003, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h28173p174630)

## Restatement

Let $K,L,M,N$ be points on the sides $AB,BC,CD,DA$, respectively,
of a convex quadrilateral $ABCD$. Write $s_1,s_2,s_3,s_4$ for the
areas of $AKN,BKL,CLM,DMN$, respectively, and $s$ for that of $ABCD$.
Prove that
$$
\sqrt[3]{s_1}+\sqrt[3]{s_2}+\sqrt[3]{s_3}+\sqrt[3]{s_4}\le 2\sqrt[3]s.
$$

## Solution

Apply the arithmetic-geometric mean inequality to
$$
\frac{s_1}{s}=\frac{[ABD]}s\cdot\frac{AK}{AB}\cdot\frac{AN}{AD}.
$$
We get
$$
3\sqrt[3]{\frac{s_1}s}\le\frac{[ABD]}s+\frac{AK}{AB}+\frac{AN}{AD}.
$$
Add this and the three analogous inequalities. The four area fractions
sum to $2$, since each diagonal divides the quadrilateral into two
triangles. The two fractions from each side sum to $1$, giving a total
of $6$ on the right, as desired. $\square$

## Formalization

Let $k,l,m,n$ denote $AK/AB,BL/BC,CM/CD,DN/DA$ and let $a,b$ be the
area fractions of $ABD,ABC$. We use $s$ for the cube root of the
total area and $x,y,z,w$ for the four other cube roots.
-/

namespace Bariz.Turkey.MO2003.P2

private lemma bound {a b c s x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : 0 < s) (eq : x ^ 3 = s ^ 3 * a * b * c) :
    3 * x ≤ s * (a + b + c) := by
  have h : (3 * x) ^ 3 ≤ (s * (a + b + c)) ^ 3 := by
    have h₁ : 0 ≤ s ^ 3 * (4 * (a + b) + c) * (a + b - 2 * c) ^ 2 := by positivity
    have h₂ : 0 ≤ s ^ 3 * 27 * c * (a - b) ^ 2 := by positivity
    linarith only [eq, h₁, h₂]
  by_contra! bad
  have pos : 0 ≤ s * (a + b + c) := by positivity
  exact (not_le.mpr (pow_lt_pow_left₀ bad pos (by decide : 3 ≠ 0))) h

public theorem solution {a b k l m n s x y z w : ℝ} (hs : 0 < s)
    (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (hk : 0 ≤ k ∧ k ≤ 1) (hl : 0 ≤ l ∧ l ≤ 1)
    (hm : 0 ≤ m ∧ m ≤ 1) (hn : 0 ≤ n ∧ n ≤ 1)
    (ak : x ^ 3 = s ^ 3 * a * k * (1 - n))
    (bl : y ^ 3 = s ^ 3 * b * l * (1 - k))
    (cm : z ^ 3 = s ^ 3 * (1 - a) * m * (1 - l))
    (dn : w ^ 3 = s ^ 3 * (1 - b) * n * (1 - m)) :
    x + y + z + w ≤ 2 * s := by
  linarith only [bound ha.1 hk.1 (sub_nonneg.mpr hn.2) hs ak,
    bound hb.1 hl.1 (sub_nonneg.mpr hk.2) hs bl,
    bound (sub_nonneg.mpr ha.2) hm.1 (sub_nonneg.mpr hl.2) hs cm,
    bound (sub_nonneg.mpr hb.2) hn.1 (sub_nonneg.mpr hm.2) hs dn]

end Bariz.Turkey.MO2003.P2
