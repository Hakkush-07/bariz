module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Turkey Mathematical Olympiad 1993, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h116381p661112)

## Restatement

Let $(a_n)$ be a sequence of positive integers such that
$0<a_{n+1}-a_n<\sqrt{a_n}$ for all $n\ge1$. Prove that for any real
numbers $0<x<y<1$ there are positive integers $k,m$ with
$$
x<\frac{a_k}{a_m}<y.
$$

## Solution

Since the terms are strictly increasing integers, they are unbounded.
Choose $m$ so large that $x a_m>a_1$ and $(y-x)^2a_m>1$. Let $k$ be
the first index with $a_k>x a_m$. Such an index exists because $x<1$,
and $k>1$. Then $a_{k-1}\le x a_m<a_m$, so
$$
a_k<a_{k-1}+\sqrt{a_{k-1}}
\le x a_m+\sqrt{a_m}<x a_m+(y-x)a_m=y a_m.
$$
Division by $a_m$ finishes the proof. $\square$
-/

namespace Bariz.Turkey.MO1993.P4

public theorem solution (a : ℕ → ℕ) (pos : ∀ n ≥ 1, 0 < a n)
    (step : ∀ n ≥ 1, 0 < (a (n + 1) : ℝ) - a n ∧
      (a (n + 1) : ℝ) - a n < √(a n : ℝ))
    {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y < 1) :
    ∃ k ≥ 1, ∃ m ≥ 1, x < (a k : ℝ) / a m ∧ (a k : ℝ) / a m < y := by
  have lower (n : ℕ) (hn : 1 ≤ n) : n ≤ a n := by
    induction n, hn using Nat.le_induction with
    | base => exact pos 1 le_rfl
    | succ n hn ih =>
      have : a n < a (n + 1) := by exact_mod_cast sub_pos.mp (step n hn).1
      omega
  have hd := sub_pos.mpr hxy
  obtain ⟨m, hm⟩ := exists_nat_gt (max ((a 1 : ℝ) / x) (1 / (y - x) ^ 2))
  have mp : 1 ≤ m := by
    have : (0 : ℝ) < m := lt_trans (by positivity) hm
    exact_mod_cast this
  have large : (m : ℝ) ≤ a m := by exact_mod_cast lower m mp
  obtain ⟨s, t⟩ := max_lt_iff.mp (hm.trans_le large)
  have hs := (div_lt_iff₀ hx).mp s
  have ht := (div_lt_iff₀ (by positivity : 0 < (y - x) ^ 2)).mp t
  have am : (0 : ℝ) < a m := by exact_mod_cast pos _ mp
  have small : √(a m : ℝ) < (y - x) * a m := by
    apply Real.sqrt_lt' (by positivity) |>.mpr
    linarith only [mul_lt_mul_of_pos_right ht am]
  have cross : ∃ n, 1 ≤ n ∧ x * a m < a n :=
    ⟨m, mp, mul_lt_of_lt_one_left am (hxy.trans hy)⟩
  let k := Nat.find cross
  obtain ⟨hk, h⟩ := Nat.find_spec cross
  change 1 ≤ k at hk
  change x * a m < a k at h
  have big : 1 < k := by
    refine lt_of_le_of_ne hk ?_
    intro e; rw [← e] at h
    linarith
  have prev : (a (k - 1) : ℝ) ≤ x * a m := by
    by_contra! bad
    exact Nat.find_min cross (show k - 1 < k by omega) ⟨by omega, bad⟩
  have bound := Real.sqrt_le_sqrt (prev.trans (mul_lt_of_lt_one_left am (hxy.trans hy)).le)
  have gap := (step (k - 1) (by omega)).2
  rw [Nat.sub_add_cancel hk] at gap
  exact ⟨k, hk, m, mp, (lt_div_iff₀ am).mpr h, (div_lt_iff₀ am).mpr (by linarith)⟩

end Bariz.Turkey.MO1993.P4
