module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Order.Bounds.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2018, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1615887p10101627)

## Restatement

Let $a_0,\ldots,a_{100}$ and $b_1,\ldots,b_{100}$ be real numbers such that for
each $0\le i<100$,
$$
(a_{i+1},b_{i+1})=\left(\frac{a_i}2,\frac12-a_i\right)
\quad\text{or}\quad
(a_{i+1},b_{i+1})=(2a_i^2,a_i).
$$
If $a_{100}\le a_0$, find the maximum of $b_1+\cdots+b_{100}$.

## Solution

**Answer.** $50$.

If $a_0<0$, the first step gives $a_1>a_0$, and either rule keeps every
subsequent term strictly above $a_0$, a contradiction. Hence $a_0\ge0$
and all $a_i$ are nonnegative.

Now $\tfrac12+a_{i+1}-a_i-b_{i+1}$ is either $\tfrac{a_i}2$ or
$2(a_i-\tfrac12)^2$. Summing gives
$$
\sum_{i=1}^{100}b_i\le50+a_{100}-a_0\le50.
$$
Taking $a_i=0$ throughout and always using the first rule gives equality.
$\square$
-/

namespace Bariz.Turkey.TST2018.P6

open Finset

/-- The two possible steps, with the final value bounded by the initial one. -/
@[expose] public def Valid (n : ℕ) (a b : ℕ → ℝ) : Prop :=
  a n ≤ a 0 ∧ ∀ i < n,
    (a (i + 1) = a i / 2 ∧ b (i + 1) = 1 / 2 - a i) ∨
    (a (i + 1) = 2 * a i ^ 2 ∧ b (i + 1) = a i)

private lemma nonnegative {n : ℕ} {a b : ℕ → ℝ} (hn : 0 < n) (h : Valid n a b) :
    ∀ i ≤ n, 0 ≤ a i := by
  have h₀ : 0 ≤ a 0 := by
    by_contra! hneg
    have higher (i : ℕ) (hi : i < n) : a 0 < a (i + 1) := by
      induction i with
      | zero =>
        rcases h.2 0 hi with h' | h' <;> linarith [sq_nonneg (a 0)]
      | succ i ih =>
        have := ih (by omega)
        rcases h.2 (i + 1) hi with h' | h' <;> linarith [sq_nonneg (a (i + 1))]
    have last := higher (n - 1) (by omega)
    rw [Nat.sub_add_cancel hn] at last
    exact last.not_ge h.1
  intro i hi
  induction i with
  | zero => exact h₀
  | succ i ih =>
    have := ih (by omega)
    rcases h.2 i hi with h' | h' <;> linarith [sq_nonneg (a i)]

public theorem maximum (n : ℕ) (hn : 0 < n) :
    IsGreatest {s : ℝ | ∃ a b, Valid n a b ∧ s = ∑ i ∈ range n, b (i + 1)} (n / 2 : ℝ) := by
  constructor
  · refine ⟨fun _ => 0, fun _ => 1 / 2, ⟨le_rfl, fun _ _ => Or.inl ?_⟩, ?_⟩
    · simp
    · simp [div_eq_mul_inv]
  rintro s ⟨a, b, h, rfl⟩
  have bound (k : ℕ) (hk : k ≤ n) : ∑ i ∈ range k, b (i + 1) ≤ k / 2 + a k - a 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, Nat.cast_succ]
      have := ih (by omega)
      rcases h.2 k hk with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · linarith [nonnegative hn h k (by omega)]
      · linarith [sq_nonneg (a k - 1 / 2)]
  linarith [bound n le_rfl, h.1]

public theorem solution :
    IsGreatest {s : ℝ | ∃ a b, Valid 100 a b ∧ s = ∑ i ∈ range 100, b (i + 1)} 50 := by
  convert maximum 100 (by decide) using 1
  norm_num

end Bariz.Turkey.TST2018.P6
