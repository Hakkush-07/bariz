module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Group.Even
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Turkey JBMO Team Selection Test 2018, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2043814p14473238)

## Restatement

Let $a_1,\ldots,a_{1000}$ be integers such that $a_1=3$, $a_2=7$ and
$$
a_{n+1}-a_n=4\prod_{i=1}^{n-1}(a_i+a_{i+1})
\qquad (2\le n\le 999).
$$
For how many indices $1\le n\le 1000$ is $a_n+2018$ a perfect square?

## Solution

**Answer.** Two, namely $n=2$ and $n=4$.

The given formula also holds for $n=1$ if we take the empty product
to be $1$. Therefore, for $n\ge 2$,
$$
a_{n+1}-a_n=(a_n-a_{n-1})(a_n+a_{n-1})=a_n^2-a_{n-1}^2.
$$
It follows that $a_{n+1}-a_n^2=a_2-a_1^2=-2$.

The first four terms are $3,7,47,2207$. Adding $2018$ gives
$2021,45^2,2065,65^2$, with $44^2<2021<45^2<2065<46^2$.
The sequence is increasing, so for $n\ge4$ we have $a_n\ge2207$ and
$$
a_n^2<a_{n+1}+2018=a_n^2+2016<(a_n+1)^2.
$$
This rules out all remaining indices. $\square$
-/

namespace Bariz.Turkey.JTST2018.P5

open Finset

private lemma gap {m x : ℤ} (lo : m ^ 2 < x) (hi : x < (m + 1) ^ 2) :
    ¬ IsSquare x := by
  rintro ⟨r, rfl⟩
  have : r ≤ m := by
    by_contra! h
    nlinarith [show m + 1 ≤ r by omega, show 0 ≤ m by nlinarith]
  have : -r ≤ m := by
    by_contra! h
    nlinarith [show m + 1 ≤ -r by omega, show 0 ≤ m by nlinarith]
  nlinarith

open scoped Classical in
public theorem solution (a : ℕ → ℤ) (first : a 1 = 3) (second : a 2 = 7)
    (recurrence : ∀ n, 2 ≤ n → n < 1000 →
      a (n + 1) - a n = 4 * ∏ i ∈ range (n - 1), (a (i + 1) + a (i + 2))) :
    {n ∈ Icc 1 1000 | IsSquare (a n + 2018)} = {2, 4} := by
  have step (n : ℕ) (hn : 1 ≤ n) (h : n < 1000) :
      a (n + 1) - a n = 4 * ∏ i ∈ range (n - 1), (a (i + 1) + a (i + 2)) := by
    by_cases e : n = 1
    · subst n
      norm_num [first, second]
    exact recurrence n (by omega) h
  have simple (n : ℕ) (hn : 1 ≤ n) (h : n < 1000) : a (n + 1) = a n ^ 2 - 2 := by
    induction n, hn using Nat.le_induction with
    | base => norm_num [first, second]
    | succ n hn ih =>
      have eq := step (n + 1) (by omega) h
      rw [show n + 1 - 1 = n - 1 + 1 by omega, prod_range_succ,
        show n - 1 + 2 = n + 1 by omega, Nat.sub_add_cancel hn,
        ← mul_assoc, ← step n hn (by omega)] at eq
      have diff : a (n + 2) - a (n + 1) = a (n + 1) ^ 2 - a n ^ 2 :=
        eq.trans (by ring)
      linarith [ih (by omega)]
  have third : a 3 = 47 := by norm_num [simple 2 (by decide) (by decide), second]
  have fourth : a 4 = 2207 := by norm_num [simple 3 (by decide) (by decide), third]
  have bound (n : ℕ) (hn : 4 ≤ n) (h : n ≤ 1000) : 2207 ≤ a n := by
    induction n, hn using Nat.le_induction with
    | base => exact fourth.ge
    | succ n hn ih =>
      rw [simple n (by omega) (by omega)]
      nlinarith [ih (by omega)]
  ext n
  simp only [mem_filter, mem_Icc, mem_insert, mem_singleton]
  constructor
  · rintro ⟨⟨hn, h⟩, hs⟩
    by_cases small : n ≤ 4
    · interval_cases n
      · rw [first] at hs
        exact (gap (m := 44) (by decide) (by decide) hs).elim
      · exact Or.inl rfl
      · rw [third] at hs
        exact (gap (m := 45) (by decide) (by decide) hs).elim
      · exact Or.inr rfl
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [simple m (by omega) (by omega)] at hs
    exact (gap (m := a m) (by linarith) (by nlinarith [bound m (by omega) (by omega)]) hs).elim
  · rintro (rfl | rfl)
    · exact ⟨by decide, 45, by rw [second]; decide⟩
    · exact ⟨by decide, 65, by rw [fourth]; decide⟩

end Bariz.Turkey.JTST2018.P5
