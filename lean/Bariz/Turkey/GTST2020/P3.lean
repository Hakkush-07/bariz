module

public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Ring

/-!
# Turkey EGMO Team Selection Test 2020, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2001828p13995212)

## Restatement

There are $33!$ empty boxes numbered from $1$ to $33!$. At each step
we choose the empty box with the smallest number, transfer one ball to it
from each box with a smaller number and add one more ball to it.
After $33!$ steps, which is the first nonempty box and how many balls
does it contain?

## Solution

**Answer.** Box $36$ contains $31$ balls and all earlier boxes are empty.

Let $b_i$ be the number of balls in box $i$ after $t$ moves. Clearly
$0\le b_i\le i$, since this box gets exactly $i$ balls when filled and
can only lose balls until it is empty again.

Now consider the first $i$ boxes together. Their total increases by $1$
if the box we fill is among them, and decreases by $i$ otherwise. Thus
$$
b_1+\cdots+b_i\equiv t\pmod{i+1}.
$$
Consequently if the preceding boxes are empty, $b_i$ is exactly the
remainder of $t$ modulo $i+1$.

Since every integer from $2$ to $36$ divides $33!$, the first $35$ boxes
are empty. Finally, by Wilson's theorem,
$$
-6\cdot33!\equiv36!\equiv-1\pmod{37},
$$
so $b_{36}=31$. $\square$
-/

namespace Bariz.Turkey.GTST2020.P3

open Finset

/-- Box i+1 is represented by the index i. -/
@[expose] public def fill (x : ℕ → ℕ) (k i : ℕ) :=
  if i < k then x i - 1 else if i = k then k + 1 else x i

public inductive Moves (n : ℕ) : ℕ → (ℕ → ℕ) → Prop where
  | start : Moves n 0 (fun _ => 0)
  | step {t x} (prev : Moves n t x) (k : ℕ) (bound : k < n) (empty : x k = 0)
      (earlier : ∀ i < k, 0 < x i) : Moves n (t + 1) (fill x k)

variable {n t k : ℕ} {x : ℕ → ℕ}

private lemma possible (ht : t ≤ n) :
    ∃ x, Moves n t x ∧ ∀ i, t ≤ i → x i = 0 := by
  induction t with
  | zero => exact ⟨_, .start, fun _ _ => rfl⟩
  | succ t ih =>
    obtain ⟨x, h, tail⟩ := ih (by omega)
    have found : ∃ k, x k = 0 := ⟨t, tail t le_rfl⟩
    let k := Nat.find found
    have le : k ≤ t := Nat.find_min' found (tail t le_rfl)
    refine ⟨_, .step h k (by omega) (Nat.find_spec found) ?_, ?_⟩
    · exact fun i hi => Nat.pos_of_ne_zero (Nat.find_min found hi)
    · intro i hi
      simp [fill, show ¬ i < k by omega, show i ≠ k by omega, tail i (by omega)]

private lemma capacity (h : Moves n t x) (i : ℕ) : x i ≤ i + 1 := by
  induction h with
  | start => simp
  | step _ _ _ _ _ ih => unfold fill; split_ifs <;> omega

private def total (x : ℕ → ℕ) (i : ℕ) := ∑ j ∈ range i, x j

private lemma next (x : ℕ → ℕ) (i : ℕ) : total x (i+1) = total x i + x i := sum_range_succ _ _

private lemma change_total (empty : x k = 0) (early : ∀ i < k, 0 < x i) (i : ℕ) :
    if i ≤ k then total (fill x k) i + i = total x i
    else total (fill x k) i = total x i + 1 := by
  induction i with
  | zero => simp [total]
  | succ i ih =>
    simp only [next]
    rcases lt_trichotomy i k with lt | rfl | gt
    · have hi := early i lt
      rw [fill, ite_eq_left lt]
      split_ifs at * <;> omega
    · rw [show fill x i i = i + 1 by simp [fill]]
      split_ifs at * <;> omega
    · rw [show fill x k i = x i by simp [fill, gt.not_gt, gt.ne']]
      split_ifs at * <;> omega

private lemma remainder (h : Moves n t x) (i : ℕ) :
    ∃ q, t = total x i + (i+1) * q := by
  induction h with
  | start => exact ⟨0, by simp [total]⟩
  | @step t x p k b empty early ih =>
    obtain ⟨q, eq⟩ := ih
    have step := change_total empty early i
    split at step
    · exact ⟨q + 1, by rw [Nat.mul_succ]; omega⟩
    · exact ⟨q, by omega⟩

private lemma first_count (h : Moves n t x) {i : ℕ} (empty : ∀ j < i, x j = 0) :
    x i = t % (i+2) := by
  have zero : total x i = 0 := sum_eq_zero (fun j hj => empty j (mem_range.mp hj))
  obtain ⟨q, eq⟩ := remainder h (i+1)
  rw [eq, next, zero, zero_add, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (Nat.lt_succ_of_le (capacity h i))]

public theorem solution :
    (∃ x, Moves (Nat.factorial 33) (Nat.factorial 33) x) ∧
    ∀ x, Moves (Nat.factorial 33) (Nat.factorial 33) x →
      (∀ i < 35, x i = 0) ∧ x 35 = 31 := by
  obtain ⟨x, h, _⟩ := possible (le_rfl : Nat.factorial 33 ≤ Nat.factorial 33)
  refine ⟨⟨x, h⟩, ?_⟩
  intro y hy
  have small : ∀ i : Fin 35, Nat.factorial 33 % (i.val + 2) = 0 := by decide
  have zero (i : ℕ) (hi : i < 35) : y i = 0 := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      rw [first_count hy (fun j hj => ih j hj (hj.trans hi))]
      exact small ⟨i, hi⟩
  exact ⟨zero, (first_count hy zero).trans (by decide)⟩

end Bariz.Turkey.GTST2020.P3
