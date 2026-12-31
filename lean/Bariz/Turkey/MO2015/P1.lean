module

public import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Turkey Mathematical Olympiad 2015, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1173773p5650308)

## Restatement

Let $m,n$ be positive integers. Prove that if
$$
k=\frac{(m+n)^2}{4m(m-n)^2+4}
$$
is an integer, then it is a perfect square.

## Solution

As $4\mid(m+n)^2$, write $m=a+b$ and $n=a-b$ for integers $a,b$.
If $b=0$, then $k=a^2$. Otherwise the equation becomes
$$
a^2=k(4b^2(a+b)+1).
$$
Completing the square gives
$$
(a-2kb^2)^2-(2kb^2+b)^2=k-b^2.
$$
Put $s=2kb^2+b$. Since $b^2+b\ge0$ and $k,b^2\ge1$, we have
$s\ge kb^2\ge\max(k,b^2)$. Hence $|k-b^2|<s$.
But any square different from $s^2$ differs from it by at least
$2s-1\ge s$. We conclude that $k=b^2$, as desired. $\square$
-/

namespace Bariz.Turkey.MO2015.P1

private lemma nearest (u s : ℤ) (hs : 1 ≤ s)
    (lo : -s < u ^ 2 - s ^ 2) (hi : u ^ 2 - s ^ 2 < s) : u ^ 2 = s ^ 2 := by
  let v := (u.natAbs : ℤ)
  have hv : 0 ≤ v := by unfold v; positivity
  have e : v ^ 2 = u ^ 2 := Int.natAbs_sq u
  rcases lt_trichotomy v s with h | h | h
  · have : v ≤ s - 1 := by omega
    nlinarith
  · rw [← e, h]
  · have : s + 1 ≤ v := by omega
    nlinarith

private lemma finish (a b k : ℤ) (hk : 0 < k)
    (h : a ^ 2 = k * (4 * b ^ 2 * (a + b) + 1)) : IsSquare k := by
  by_cases zero : b = 0
  · subst b
    exact ⟨a, by simpa [sq] using h.symm⟩
  have hb : 1 ≤ b ^ 2 := by
    have := sq_pos_of_ne_zero zero
    omega
  have aux : 0 ≤ b ^ 2 + b := by
    rcases le_or_gt 0 b with pos | neg
    · linarith
    · nlinarith [show b ≤ -1 by omega]
  let s := 2 * k * b ^ 2 + b
  have bound : k * b ^ 2 ≤ s := by
    unfold s
    nlinarith [show 1 ≤ k by omega]
  have small : k ≤ s := le_trans (by nlinarith) bound
  have big : b ^ 2 ≤ s := le_trans (by nlinarith [show 1 ≤ k by omega]) bound
  have e : (a - 2 * k * b ^ 2) ^ 2 - s ^ 2 = k - b ^ 2 := by
    unfold s
    linear_combination h
  have eq := nearest (a - 2 * k * b ^ 2) s (by omega) (by omega) (by omega)
  exact ⟨b, by rw [← sq]; omega⟩

public theorem solution (m n k : ℤ) (hm : 0 < m) (hn : 0 < n)
    (h : (m + n) ^ 2 = k * (4 * m * (m - n) ^ 2 + 4)) : IsSquare k := by
  have hk : 0 < k := by
    by_contra! he
    have den : 0 < 4 * m * (m - n) ^ 2 + 4 := by positivity
    have bad := mul_nonpos_of_nonpos_of_nonneg he den.le
    exact (sq_pos_of_pos (add_pos hm hn)).not_ge (h.le.trans bad)
  have even : Even ((m + n) ^ 2) :=
    ⟨k * (2 * m * (m - n) ^ 2 + 2), by rw [h]; ring⟩
  obtain ⟨a, ha⟩ := (Int.even_pow.mp even).1
  let b := m - a
  have em : m = a + b := by unfold b; omega
  have en : n = a - b := by unfold b; omega
  rw [em, en] at h
  apply finish a b k hk
  apply mul_left_cancel₀ (by decide : (4 : ℤ) ≠ 0)
  linear_combination h

end Bariz.Turkey.MO2015.P1
