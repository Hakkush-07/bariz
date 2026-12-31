module

public import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Turkey EGMO Team Selection Test 2022, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2802965p24699184)

## Restatement

Find all pairs of integers $(a,b)$ such that
$$
a^7(a-1)=19b(19b+2).
$$

## Solution

Adding $1$ to both sides gives
$$
(19b+1)^2=(a^2-a+1)(a^6-a^4-a^3+a+1).
$$
Write $X,Y$ for the two factors on the right. Since $a^3\equiv-1\pmod X$,
we have $Y\equiv2a+3\pmod X$. Thus any common divisor of $X,Y$ divides
$$
4X-(2a-5)(2a+3)=19.
$$
But $19\nmid (19b+1)^2$, so $X,Y$ are coprime.

It follows that $X$ is a square. For $a\ge2$ we have
$(a-1)^2<X<a^2$, and for $a\le-1$ we have $a^2<X<(a-1)^2$.
Hence $a=0$ or $1$, and then $b=0$. Both $(0,0)$ and $(1,0)$ work.
$\square$
-/

namespace Bariz.Turkey.GTST2022.P3

private lemma coprime {a b X Y : ℤ} (hx : X = a ^ 2 - a + 1)
    (hy : Y = a ^ 6 - a ^ 4 - a ^ 3 + a + 1) (h : X * Y = (19 * b + 1) ^ 2) :
    IsCoprime X Y := by
  let q := a ^ 4 + a ^ 3 - a ^ 2 - 3 * a - 2
  have factor : (4 + (2 * a - 5) * q) * X - (2 * a - 5) * Y = 19 := by
    rw [hx, hy]
    unfold q
    ring
  refine ⟨Y - b * (19 * b + 2) * (4 + (2 * a - 5) * q),
    b * (19 * b + 2) * (2 * a - 5), ?_⟩
  linear_combination h - b * (19 * b + 2) * factor

private lemma between {x t : ℤ} (hx : 2 ≤ x) (h : x ^ 2 - x + 1 = t ^ 2) : False := by
  have tsq : |t| ^ 2 = t ^ 2 := by
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_nonpos ht, neg_sq]
  have a : |t| < x := by
    by_contra! ge
    nlinarith [tsq, mul_nonneg (sub_nonneg.mpr ge) (show 0 ≤ |t| + x by
      linarith [abs_nonneg t])]
  have b : |t| ≤ x - 1 := by omega
  nlinarith [tsq, mul_nonneg (sub_nonneg.mpr b) (show 0 ≤ x - 1 + |t| by
    linarith [abs_nonneg t])]

public theorem solution (a b : ℤ) :
    a ^ 7 * (a - 1) = 19 * b * (19 * b + 2) ↔ (a = 0 ∨ a = 1) ∧ b = 0 := by
  constructor
  · intro h
    have e : (a ^ 2 - a + 1) * (a ^ 6 - a ^ 4 - a ^ 3 + a + 1) = (19 * b + 1) ^ 2 := by
      linear_combination h
    obtain ⟨t, ht | ht⟩ := Int.sq_of_isCoprime (coprime rfl rfl e) e
    · have cases : a = 0 ∨ a = 1 := by
        by_contra! hn
        rcases show 2 ≤ a ∨ 2 ≤ 1 - a by omega with ge | ge
        · exact between ge ht
        · exact between (t := t) ge (by linarith)
      refine ⟨cases, ?_⟩
      have z : 19 * b * (19 * b + 2) = 0 := by
        rw [← h]
        rcases cases with rfl | rfl <;> norm_num
      rcases mul_eq_zero.mp z with h' | h' <;> omega
    · nlinarith [sq_nonneg t, sq_nonneg (2 * a - 1)]
  · rintro ⟨rfl | rfl, rfl⟩ <;> norm_num

end Bariz.Turkey.GTST2022.P3
