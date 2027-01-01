module

public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Nth
import Mathlib.Order.Hom.Set

/-!
# Turkey Junior Mathematical Olympiad 1996, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h517007p2908445)

## Restatement

List the positive integers whose decimal digits all belong to $\{1,6,9\}$
in increasing order, starting with $1,6,9,11,16,\ldots$.

(a) What is the position of $1996$?

(b) What is the $1996$th term?

## Solution

Write $a_k$ for term $k$, adjoining $a_0=0$ for the empty prefix.
The terms come in triples
$$
a_{3q+1}=10a_q+1,\qquad a_{3q+2}=10a_q+6,\qquad a_{3q+3}=10a_q+9.
$$
Indeed, deleting the last digit always leaves an allowed prefix, and
a larger prefix gives a larger number regardless of the final digit.
Starting with $1$, the successive prefixes $1,19,199,1996$ therefore
have indices $1,6,21,65$. For the other direction, repeatedly replacing
$k$ by $\lfloor(k-1)/3\rfloor$ gives
$$1996,\ 665,\ 221,\ 73,\ 24,\ 7,\ 2,\ 0.$$
Reading the appended digits in reverse gives $6191661$. Thus the answers
are $65$ and $6191661$. $\square$

## Formalization

The first positive term has index $0$ in Lean's `Nat.nth`.
-/

namespace Bariz.Turkey.JMO1996.P2

@[expose] public def Allowed (x : ℕ) : Prop :=
  0 < x ∧ ∀ d ∈ Nat.digits 10 x, d = 1 ∨ d = 6 ∨ d = 9

private def last (k : ℕ) : ℕ :=
  if k % 3 = 0 then 1 else if k % 3 = 1 then 6 else 9

private def term : ℕ → ℕ
  | 0 => 0
  | k + 1 => 10 * term (k / 3) + last k
termination_by k => k
decreasing_by omega

private lemma digit (k : ℕ) : last k = 1 ∨ last k = 6 ∨ last k = 9 := by
  unfold last
  split_ifs <;> omega

private lemma increasing : StrictMono term := by
  intro a b
  induction b using Nat.strong_induction_on generalizing a with
  | ind b ih =>
    intro hab
    cases b with
    | zero => omega
    | succ b =>
      rw [term]
      cases a with
      | zero => rw [term]; have := digit b; omega
      | succ a =>
        rw [term]
        rcases lt_or_eq_of_le (show a / 3 ≤ b / 3 by omega) with lt | eq
        · have ht := ih (b / 3) (by omega) lt
          have := digit a
          have := digit b
          omega
        · rw [eq]
          unfold last
          split_ifs <;> omega

private lemma valid (k : ℕ) :
    ∀ d ∈ Nat.digits 10 (term k), d = 1 ∨ d = 6 ∨ d = 9 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => simp [term]
    | succ k =>
      have hd := digit k
      rw [term]
      rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) (by omega)]
      rw [show (10 * term (k / 3) + last k) / 10 = term (k / 3) by omega]
      intro d h
      rcases List.mem_cons.mp h with e | e
      · omega
      exact ih _ (by omega) _ e

private lemma covers (x : ℕ) (hx : ∀ d ∈ Nat.digits 10 x, d = 1 ∨ d = 6 ∨ d = 9) :
    ∃ k, term k = x := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases h : x = 0
    · exact ⟨0, by rw [term, h]⟩
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) h] at hx
    obtain ⟨k, hk⟩ := ih (x / 10) (by omega) (fun d e => hx d (List.mem_cons_of_mem _ e))
    rcases hx (x % 10) (List.mem_cons_self ..) with e | e | e
    · refine ⟨3 * k + 1, ?_⟩
      rw [term, show 3 * k / 3 = k by omega, hk, last]
      split_ifs <;> omega
    · refine ⟨3 * k + 1 + 1, ?_⟩
      rw [term, show (3 * k + 1) / 3 = k by omega, hk, last]
      split_ifs <;> omega
    · refine ⟨3 * k + 2 + 1, ?_⟩
      rw [term, show (3 * k + 2) / 3 = k by omega, hk, last]
      split_ifs <;> omega

private lemma enumerate : Nat.nth Allowed = fun n => term (n + 1) := by
  have mono : StrictMono (fun n => term (n + 1)) := fun _ _ lt =>
    increasing (Nat.succ_lt_succ lt)
  have eq : Set.range (fun n => term (n + 1)) = Set.ofPred Allowed := by
    ext x
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨by rw [← show term 0 = 0 by rw [term]]; exact increasing (by omega), valid _⟩
    · rintro ⟨pos, hx⟩
      obtain ⟨k, hk⟩ := covers x hx
      cases k with
      | zero => rw [term] at hk; omega
      | succ k => exact ⟨k, hk⟩
  have inf := eq ▸ Set.infinite_range_of_injective mono.injective
  exact (Nat.nth_strictMono inf).eq_of_range_eq mono ((Nat.range_nth_of_infinite inf).trans eq.symm)

public theorem solution : Nat.nth Allowed 64 = 1996 ∧ Nat.nth Allowed 1995 = 6191661 := by
  rw [enumerate]
  norm_num [term, last]

end Bariz.Turkey.JMO1996.P2
