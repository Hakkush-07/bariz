module

public import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Turkey Junior Mathematical Olympiad 2023, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3222139p29485862)

## Restatement

Let $m,n$ be distinct relatively prime positive integers. Prove that
$$
\frac{n^4+m}{m^2+n^2},\qquad \frac{n^4-m}{m^2-n^2}
$$
cannot both be integers.

## Solution

Suppose the two fractions are integers $u,v$, respectively. Put $A=m^2+n^2$,
$B=m^2-n^2$ and $D=mn^2-1$. Subtracting the first fraction from $n^2$
and adding the second to $n^2$ gives
$$
n^2-u=\frac{mD}{A},\qquad n^2+v=\frac{mD}{B}.
$$
Adding these equalities gives $AB\mid 2m^3D$. Since both $A$ and $B$ are
relatively prime to $m$, we get $AB\mid 2D$.

But $m\ne n$, so $D>0$ and
$$
|AB|=|m-n|(m+n)(m^2+n^2)\ge (m+n)\cdot 2mn>2D,
$$
a contradiction. $\square$
-/

namespace Bariz.Turkey.JMO2023.P3

variable {m n : ℤ}

lemma divisibility (cop : IsCoprime m n)
    (ha : m ^ 2 + n ^ 2 ∣ n ^ 4 + m) (hb : m ^ 2 - n ^ 2 ∣ n ^ 4 - m) :
    (m ^ 2 + n ^ 2) * (m ^ 2 - n ^ 2) ∣ 2 * (m * n ^ 2 - 1) := by
  have h : IsCoprime (n ^ 2) m := cop.symm.pow_left
  have ca : IsCoprime (m ^ 2 + n ^ 2) m := by rw [sq m]; exact h.mul_add_left_left _
  have cb : IsCoprime (m ^ 2 - n ^ 2) m := by rw [sq m, IsCoprime.mul_sub_left_left_iff]; exact h
  apply (show IsCoprime _ (m ^ 3) from (ca.mul_left cb).pow_right).dvd_of_dvd_mul_left
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hb
  use 2 * n ^ 2 - u + v
  linear_combination -(m ^ 2 - n ^ 2) * hu + (m ^ 2 + n ^ 2) * hv

/-- The second fraction is defined only when the positive integers differ. -/
public theorem solution (hm : 0 < m) (hn : 0 < n) (ne : m ≠ n) (cop : IsCoprime m n) :
    ¬ (m ^ 2 + n ^ 2 ∣ n ^ 4 + m ∧ m ^ 2 - n ^ 2 ∣ n ^ 4 - m) := by
  rintro ⟨ha, hb⟩
  have h : 0 < 2 * (m * n ^ 2 - 1) := by
    have hn' : 1 ≤ n ^ 2 := by nlinarith
    nlinarith [show 3 ≤ m + n by omega, show n ≤ n ^ 2 by nlinarith,
      mul_nonneg (show 0 ≤ m - 1 by omega) (sub_nonneg.mpr hn')]
  have dvd := divisibility cop ha hb
  rw [← abs_dvd, sq_sub_sq, abs_mul, abs_mul, abs_of_pos (show 0 < m + n by omega),
    abs_of_pos (show 0 < m ^ 2 + n ^ 2 by positivity)] at dvd
  have gap : 1 ≤ |m - n| := by
    have := abs_pos.mpr (sub_ne_zero.mpr ne)
    omega
  apply (Int.le_of_dvd h dvd).not_gt
  calc
    _ < 2 * m * n * (m + n) := by nlinarith [show 0 < m ^ 2 * n by positivity]
    _ ≤ (m ^ 2 + n ^ 2) * ((m + n) * |m - n|) := by
      gcongr
      · nlinarith [sq_nonneg (m - n)]
      · exact le_mul_of_one_le_right (by omega) gap

end Bariz.Turkey.JMO2023.P3
