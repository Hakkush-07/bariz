module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Turkey Mathematical Olympiad 2018, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1747643p11382264)

## Restatement

Find all pairs $(x,y)$ of real numbers satisfying
$$
x^2+y^2+x+y=xy(x+y)-\frac{10}{27},\qquad |xy|\le\frac{25}9.
$$

## Solution

**Answer.** $(-1/3,-1/3)$ and $(5/3,5/3)$.

Put $s=x+y$ and $p=xy$. The equation gives
$$
p(s+2)=s^2+s+\frac{10}{27}.
$$
Since
$$
(81p+225)(s+2)=(9s+17)^2+191>0
$$
and $p\ge-25/9$, we get $s+2>0$. Thus
$$
(3s-10)(9s+14)=(27p-75)(s+2)\le0,
$$
so $s\le10/3$. Now
$$
0\le27(s+2)(x-y)^2=(3s-10)(3s+2)^2\le0.
$$
Hence $x=y$ and $s$ is either $10/3$ or $-2/3$. Both pairs work. $\square$
-/

namespace Bariz.Turkey.MO2018.P1

private lemma bounds {s p : ℝ} (eq : p * (s + 2) = s ^ 2 + s + 10 / 27)
    (bound : |p| ≤ 25 / 9) : 0 < s + 2 ∧ 3 * s ≤ 10 := by
  obtain ⟨lo, hi⟩ := abs_le.mp bound
  have pos : 0 < s + 2 := by
    by_contra! neg
    have bad := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 81 * p + 225 by linarith) neg
    linarith [sq_nonneg (9 * s + 17)]
  refine ⟨pos, ?_⟩
  have up := mul_nonpos_of_nonpos_of_nonneg (show 27 * p - 75 ≤ 0 by linarith) pos.le
  by_contra! gt
  linarith [mul_pos (show 0 < 3 * s - 10 by linarith) (show 0 < 9 * s + 14 by linarith)]

public theorem solution (x y : ℝ) :
    (x ^ 2 + y ^ 2 + x + y = x * y * (x + y) - 10 / 27 ∧ |x * y| ≤ 25 / 9) ↔
      (x = -1 / 3 ∧ y = -1 / 3) ∨ (x = 5 / 3 ∧ y = 5 / 3) := by
  constructor
  · rintro ⟨eq, bound⟩
    obtain ⟨pos, up⟩ := bounds (s := x + y) (by linarith) bound
    have identity : 27 * (x + y + 2) * (x - y) ^ 2 =
        (3 * (x + y) - 10) * (3 * (x + y) + 2) ^ 2 := by
      linear_combination 108 * eq
    have zero : 27 * (x + y + 2) * (x - y) ^ 2 = 0 := by
      apply le_antisymm _ (by positivity)
      rw [identity]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr up) (sq_nonneg _)
    have same := sq_eq_zero_iff.mp ((mul_eq_zero.mp zero).resolve_left (by positivity))
    rcases mul_eq_zero.mp (identity.symm.trans zero) with h | h
    · right
      constructor <;> linarith
    · have := sq_eq_zero_iff.mp h
      left
      constructor <;> linarith
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num [abs_le]

end Bariz.Turkey.MO2018.P1
