module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Logic.Function.Iterate

/-!
# Turkey Mathematical Olympiad 2001, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h434848p2453886)

## Restatement

A sequence $(x_n)_{n\in\mathbb Z}$ of real numbers is bounded above and
satisfies
$$
x_{n+1}=\frac{x_n^2+10}7
$$
for every integer $n$. Find all possible values of $x_0$.

## Solution

All the terms are positive. The identity
$$
7(x_{n+1}-x_n)=(x_n-2)(x_n-5)
$$
shows that if $x_0>5$, each subsequent step increases the sequence by
at least $3(x_0-5)/7$, contrary to boundedness.

Now suppose $x_0<2$. Whenever $x_n<2$, we have $x_{n-1}<2$ by the
recurrence, so $x_{n-1}<x_n$. Going backwards from $x_0$, the terms
therefore decrease by at least $3(2-x_0)/7$ at each step, contrary
to positivity.

Conversely, both $t\mapsto(t^2+10)/7$ and its inverse on $[2,5]$,
$t\mapsto\sqrt{7t-10}$, map $[2,5]$ into itself. Starting anywhere
in this interval and iterating these maps forwards and backwards
gives a suitable sequence. Thus the answer is $[2,5]$. $\square$
-/

namespace Bariz.Turkey.MO2001.P2

private noncomputable def next (t : ℝ) := (t ^ 2 + 10) / 7

private noncomputable def prev (t : ℝ) := √(7 * t - 10)

private lemma step_next {t : ℝ} (ht : 2 ≤ t ∧ t ≤ 5) :
    2 ≤ next t ∧ next t ≤ 5 := by
  unfold next
  constructor <;> nlinarith [ht.1, ht.2]

private lemma step_prev {t : ℝ} (ht : 2 ≤ t ∧ t ≤ 5) :
    (2 ≤ prev t ∧ prev t ≤ 5) ∧ next (prev t) = t := by
  have hs : prev t ^ 2 = 7 * t - 10 := Real.sq_sqrt (by linarith [ht.1])
  have hp : 0 ≤ prev t := Real.sqrt_nonneg _
  exact ⟨⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩, by unfold next; linarith⟩

private noncomputable def orbit (t : ℝ) : ℤ → ℝ
  | .ofNat n => next^[n] t
  | .negSucc n => prev^[n + 1] t

private lemma construct {t : ℝ} (ht : 2 ≤ t ∧ t ≤ 5) :
    (∀ n, orbit t (n + 1) = next (orbit t n)) ∧ ∀ n, orbit t n ≤ 5 := by
  have hp (n : ℕ) : 2 ≤ prev^[n] t ∧ prev^[n] t ≤ 5 := by
    induction n with
    | zero => exact ht
    | succ n ih => rw [Function.iterate_succ_apply']; exact (step_prev ih).1
  have hn (n : ℕ) : 2 ≤ next^[n] t ∧ next^[n] t ≤ 5 := by
    induction n with
    | zero => exact ht
    | succ n ih => rw [Function.iterate_succ_apply']; exact step_next ih
  constructor
  · rintro (n | n)
    · exact Function.iterate_succ_apply' next n t
    · have inv := (step_prev (hp n)).2
      rw [← Function.iterate_succ_apply' prev n t] at inv
      cases n <;> exact inv.symm
  · rintro (n | n)
    · exact (hn n).2
    · exact (hp (n + 1)).2

public theorem solution (t : ℝ) : (∃ x : ℤ → ℝ, x 0 = t ∧
    (∀ i, x (i + 1) = (x i ^ 2 + 10) / 7) ∧ ∃ M, ∀ i, x i ≤ M) ↔ 2 ≤ t ∧ t ≤ 5 := by
  constructor
  · rintro ⟨x, rfl, h, M, hm⟩
    have pos (i) : 0 < x i := by
      have hi := h (i - 1)
      rw [sub_add_cancel] at hi
      linarith [sq_nonneg (x (i - 1))]
    constructor
    · by_contra! h0
      let d := 3 * (2 - x 0) / 7
      have hd : 0 < d := by unfold d; linarith
      have bound (k : ℕ) : x (-(k : ℤ)) ≤ x 0 - k * d := by
        induction k with
        | zero => simp
        | succ k ih =>
          have e := h (-(↑(k + 1 : ℕ) : ℤ))
          rw [show -(↑(k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) by omega] at e
          have hx := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hd.le
          have prev_le : x (-(↑(k + 1 : ℕ) : ℤ)) ≤ x (-(k : ℤ)) := by
            nlinarith [sq_nonneg (x (-(↑(k + 1 : ℕ) : ℤ)) - 2)]
          rw [Nat.cast_succ (R := ℝ)]
          unfold d at *
          nlinarith [sq_nonneg (x (-(↑(k + 1 : ℕ) : ℤ)) - 2)]
      obtain ⟨k, hk⟩ := exists_nat_gt (x 0 / d)
      linarith only [bound k, pos (-(k : ℤ)), (div_lt_iff₀ hd).mp hk]
    · by_contra! h0
      let d := 3 * (x 0 - 5) / 7
      have hd : 0 < d := by unfold d; linarith
      have bound (k : ℕ) : x 0 + k * d ≤ x k := by
        induction k with
        | zero => simp
        | succ k ih =>
          have hx := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hd.le
          rw [Nat.cast_succ, Nat.cast_succ, h]
          unfold d at *
          nlinarith [sq_nonneg (x k - 5)]
      obtain ⟨k, hk⟩ := exists_nat_gt (M / d)
      linarith only [hm k, bound k, h0, (div_lt_iff₀ hd).mp hk]
  · intro ht
    exact ⟨orbit t, rfl, (construct ht).1, 5, (construct ht).2⟩

end Bariz.Turkey.MO2001.P2
