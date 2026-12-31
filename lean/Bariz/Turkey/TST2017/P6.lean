module

public import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2017, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1423598p8011180)

## Restatement

Prove that there are no distinct positive integers $m,n$ for which
$$
\frac{4m^2n^2-1}{(m^2-n^2)^2}
$$
is an integer.

## Solution

Suppose the quotient is a positive integer $k$. Then $m$ and $n$ have
opposite parity since the numerator is odd. Put $x=(m+n)^2$, $y=(m-n)^2$
and $c=4k+2$. The equation becomes
$$
x^2+y^2=cxy+4.
$$

Take a solution in odd positive integers $x>y$ with $y$ as small as possible.
If $y=1$, then $x(x-c)=3$, which is impossible since $c\ge6$.
Thus $y\ge3$. The other root of the quadratic in $x$ is
$$
z=cy-x=\frac{y^2-4}{x}.
$$
It is an odd integer and $0<z<y$. But $(y,z)$ is another solution,
contrary to the choice of $y$. $\square$
-/

namespace Bariz.Turkey.TST2017.P6

private lemma descend (c x y : ℤ) (hc : 6 ≤ c) (he : 2 ∣ c) (hy : 0 < y)
    (lt : y < x) (hx' : ¬2 ∣ x) (hy' : ¬2 ∣ y)
    (eq : x ^ 2 + y ^ 2 = c * x * y + 4) : False := by
  by_cases one : y = 1
  · subst y
    have h : x * (x - c) = 3 := by linarith
    have pos : 0 < x - c := pos_of_mul_pos_right (by rw [h]; decide) (by omega)
    nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ x - c by omega)
      (show 0 ≤ x by omega)]
  have big : 3 ≤ y := by omega
  let z := c * y - x
  have hz : x * z = y ^ 2 - 4 := by unfold z; linarith
  have pos : 0 < z := pos_of_mul_pos_right (by rw [hz]; nlinarith) (by omega)
  have small : z < y := by
    by_contra! h
    nlinarith [mul_le_mul lt.le h hy.le (show 0 ≤ x by omega)]
  have odd : ¬2 ∣ z := by
    intro d
    apply hx'
    exact (show x = c * y - z by unfold z; ring) ▸ Int.dvd_sub (dvd_mul_of_dvd_left he y) d
  apply descend c y z hc he pos small hy' odd
  unfold z
  linear_combination eq
termination_by y.toNat
decreasing_by omega

public theorem solution (m n : ℤ) (hm : 0 < m) (hn : 0 < n) (hne : m ≠ n) :
    ¬(m ^ 2 - n ^ 2) ^ 2 ∣ 4 * m ^ 2 * n ^ 2 - 1 := by
  rintro ⟨k, hk⟩
  have pos : 0 < k := by
    apply pos_of_mul_pos_right _ (sq_nonneg (m ^ 2 - n ^ 2))
    rw [← hk]
    have hm' : 1 ≤ m ^ 2 := by nlinarith
    have hn' : 1 ≤ n ^ 2 := by nlinarith
    nlinarith [mul_le_mul hm' hn' (by decide) (sq_nonneg _)]
  have odd : ¬2 ∣ m ^ 2 - n ^ 2 := by
    intro h
    have h' : 2 ∣ 4 * m ^ 2 * n ^ 2 - 1 := hk.symm ▸
      dvd_mul_of_dvd_left (dvd_pow h (by decide : 2 ≠ 0)) k
    rw [mul_assoc 4] at h'
    omega
  have h₁ : ¬2 ∣ (m + n) ^ 2 := by
    intro h
    apply odd
    rw [show m ^ 2 - n ^ 2 = (m + n) ^ 2 - 2 * (m * n + n ^ 2) by ring]
    exact Int.dvd_sub h (dvd_mul_right _ _)
  have h₂ : ¬2 ∣ (m - n) ^ 2 := by
    intro h
    apply odd
    rw [show m ^ 2 - n ^ 2 = (m - n) ^ 2 + 2 * (m * n - n ^ 2) by ring]
    exact Int.dvd_add h (dvd_mul_right _ _)
  apply descend (4 * k + 2) _ _ (by omega) (by omega)
    (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) (by nlinarith [mul_pos hm hn]) h₁ h₂
  linear_combination 4 * hk

end Bariz.Turkey.TST2017.P6
