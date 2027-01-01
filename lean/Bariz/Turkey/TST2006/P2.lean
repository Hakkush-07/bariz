module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Basic.Finite.Sum
import Mathlib.Basic.Finite.Prod

/-!
# Turkey Team Selection Test 2006, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h87123p508185)

## Restatement

In how many ways can a $2\times n$ rectangle be divided into rectangles
with integer side lengths, where $n$ is a positive integer? Count divisions
in different positions separately.

## Solution

Let $A_n$ and $B_n$ count the divisions in which the last column belongs
to one rectangle or to two different rectangles, respectively.
We have $A_1=B_1=1$.

If two successive columns each consist of a single piece, we may either
continue the first rectangle or start a new one. If both columns are
split, we have the same two choices independently in each row. When the
type changes, no rectangle can continue across the boundary. Hence
$$
A_{n+1}=2A_n+B_n,\qquad B_{n+1}=A_n+4B_n.
$$
It follows that $T_n=A_n+B_n$ satisfies
$T_{n+2}=6T_{n+1}-7T_n$, with $T_1=2$ and $T_2=8$.
The characteristic roots are $3\pm\sqrt2$, giving
$$
T_n=\frac{4+\sqrt2}{14}(3+\sqrt2)^n+
\frac{4-\sqrt2}{14}(3-\sqrt2)^n.
$$
$\square$

## Formalization

We record a division from left to right. A Boolean records whether a
rectangle continues across a boundary where the column types agree.
When they differ there is no choice to record. These data determine
all horizontal and vertical cuts uniquely.
-/

namespace Bariz.Turkey.TST2006.P2

/-- Divisions of width $k+1$ ending in one rectangle (false) or two (true).
Each summand records the previous column type, then any continuation choices. -/
@[expose] public def History : ℕ → Bool → Type
  | 0, _ => Unit
  | k + 1, false => (History k false × Bool) ⊕ History k true
  | k + 1, true => History k false ⊕ (History k true × Bool × Bool)

/-- The final column may be of either type. -/
@[expose] public def Division : ℕ → Type
  | 0 => Empty
  | n + 1 => History n false ⊕ History n true

private instance finite (n : ℕ) (b : Bool) : Finite (History n b) := by
  induction n generalizing b with
  | zero => rw [History]; infer_instance
  | succ n ih =>
    have h₁ := ih false
    have h₂ := ih true
    cases b <;> rw [History] <;> infer_instance

private noncomputable def A (n) := Nat.card (History n false)
private noncomputable def B (n) := Nat.card (History n true)

private lemma cardBool : Nat.card Bool = 2 := by simp [Nat.card_eq_fintype_card]

private lemma nextA (n) : A (n + 1) = 2 * A n + B n := by
  unfold A B
  rw [History, Nat.card_sum, Nat.card_prod, cardBool, mul_comm]

private lemma nextB (n) : B (n + 1) = A n + 4 * B n := by
  unfold A B
  rw [History, Nat.card_sum, Nat.card_prod, Nat.card_prod,
    cardBool]
  ring

private lemma recurrence (n : ℕ) :
    (A (n + 2) : ℝ) + B (n + 2) + 7 * (A n + (B n : ℝ)) =
      6 * (A (n + 1) + (B (n + 1) : ℝ)) := by
  rw [nextA (n + 1), nextB (n + 1), nextA n, nextB n]
  push_cast
  ring

private noncomputable def formula (n : ℕ) :=
  (4 + √2) / 14 * (3 + √2) ^ n + (4 - √2) / 14 * (3 - √2) ^ n

private lemma geometric (r c : ℝ) (h : r ^ 2 + 7 = 6 * r) (n : ℕ) :
    c * r ^ (n + 2) + 7 * (c * r ^ n) = 6 * (c * r ^ (n + 1)) := by
  rw [pow_add, pow_succ r n]
  linarith only [congrArg (fun t => c * r ^ n * t) h]

private lemma formula_step (n : ℕ) :
    formula (n + 2) + 7 * formula n = 6 * formula (n + 1) := by
  have root := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  unfold formula
  linarith only [geometric (3 + √2) ((4 + √2) / 14) (by linarith) n,
    geometric (3 - √2) ((4 - √2) / 14) (by linarith) n]

private lemma count (k : ℕ) : (A k : ℝ) + B k = formula (k + 1) := by
  have ha : A 0 = 1 := by rw [A, History, Nat.card_unique]
  have hb : B 0 = 1 := by rw [B, History, Nat.card_unique]
  have root := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  induction k using Nat.twoStepInduction with
  | zero =>
    rw [ha, hb]
    norm_num [formula]
    linarith
  | one =>
    rw [show 1 = 0 + 1 from rfl, nextA, nextB, ha, hb]
    norm_num [formula]
    linarith
  | more k left right =>
    have step := recurrence k
    rw [left, right] at step
    exact add_right_cancel (step.trans (formula_step (k + 1)).symm)

public theorem solution {n : ℕ} (hn : 0 < n) :
    (Nat.card (Division n) : ℝ) =
    (4 + √2) / 14 * (3 + √2) ^ n + (4 - √2) / 14 * (3 - √2) ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Division, Nat.card_sum, Nat.cast_add]
  exact count k

end Bariz.Turkey.TST2006.P2
