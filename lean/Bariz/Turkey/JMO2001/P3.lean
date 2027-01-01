module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max

/-!
# Turkey Junior Mathematical Olympiad 2001, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h517027p2908487)

## Restatement

Eleven carriers have to transport $270$ kilograms of melons in one trip.
Each melon weighs at most $7$ kilograms and each carrier can carry at most
$30$ kilograms. Prove that this is always possible.

## Solution

Hand out the melons in decreasing order of weight. Suppose we get stuck
at a melon of weight $x$.

If $x\le6$, each carrier already has more than $30-x$ kilograms.
Including this melon, the total weight must be greater than
$$
11(30-x)+x=330-10x\ge270.
$$
If $x>6$, each carrier must already have at least four melons, since even
four melons together weigh at most $28$ kilograms. All these melons weigh
at least $x$ each, so the total weight is at least $45x>270$.

Both cases are impossible. $\square$
-/

namespace Bariz.Turkey.JMO2001.P3

open Finset

variable {V : Type} {w : V → ℝ}

/-- The load already assigned to carrier $j$. -/
@[expose] public noncomputable def load (s : Finset V) (w : V → ℝ)
    (f : V → Fin 11) (j : Fin 11) := ∑ i ∈ s with f i = j, w i

private lemma room {s : Finset V} (f : V → Fin 11) {x : ℝ} (hx : x ≤ 7)
    (hw : ∀ i ∈ s, x ≤ w i ∧ w i ≤ 7) (total : (∑ i ∈ s, w i) + x ≤ 270) :
    ∃ j, load s w f j + x ≤ 30 := by
  by_contra! stuck
  have heavy j : (270 - x) / 11 < load s w f j := by
    rcases le_or_gt x 6 with small | big
    · linarith [stuck j]
    let t := s.filter fun i => f i = j
    have low : (t.card : ℝ) * x ≤ load s w f j := by
      simpa [load, t] using
        sum_le_sum (s := t) (fun i hi => (hw i (mem_filter.mp hi).1).1)
    have high : load s w f j ≤ (t.card : ℝ) * 7 := by
      simpa [load, t] using
        sum_le_sum (s := t) (fun i hi => (hw i (mem_filter.mp hi).1).2)
    have four : (4 : ℝ) ≤ t.card := by
      have lt : 3 < t.card := by exact_mod_cast (show (3 : ℝ) < t.card by linarith [stuck j])
      exact_mod_cast lt
    linarith [mul_le_mul_of_nonneg_right four (show 0 ≤ x by linarith)]
  have h := sum_lt_sum_of_nonempty univ_nonempty (fun j _ => heavy j)
  have eq : ∑ j, load s w f j = ∑ i ∈ s, w i := by
    simp only [load, sum_filter]
    rw [sum_comm]
    simp
  rw [eq] at h
  simp at h
  linarith

private lemma assign (s : Finset V) (hw : ∀ i ∈ s, 0 < w i ∧ w i ≤ 7)
    (total : ∑ i ∈ s, w i ≤ 270) : ∃ f : V → Fin 11, ∀ j, load s w f j ≤ 30 := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | ne
    · exact ⟨fun _ => 0, by simp [load]⟩
    obtain ⟨i, hi, smallest⟩ := exists_min_image s w ne
    let t := s.erase i
    have sub : t ⊆ s := erase_subset _ _
    have sum : (∑ k ∈ t, w k) + w i ≤ 270 := (sum_erase_add _ w hi).trans_le total
    obtain ⟨f, hf⟩ := ih t (erase_ssubset hi) (fun k hk => hw k (sub hk))
      (by linarith [(hw i hi).1])
    obtain ⟨j, hj⟩ := room f (hw i hi).2
      (fun k hk => ⟨smallest k (sub hk), (hw k (sub hk)).2⟩) sum
    refine ⟨Function.update f i j, fun k => ?_⟩
    have eq : load s w (Function.update f i j) k =
        load t w f k + (if j = k then w i else 0) := by
      simp only [load, sum_filter]
      rw [← sum_erase_add _ _ hi, Function.update_self]
      refine congrArg (· + _) (sum_congr rfl fun u hu => ?_)
      rw [Function.update_of_ne (mem_erase.mp hu).1]
    rw [eq]
    split
    · subst k
      exact hj
    · simpa using hf k

public theorem solution {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 < w i ∧ w i ≤ 7)
    (total : ∑ i, w i = 270) : ∃ f : Fin n → Fin 11, ∀ j, load univ w f j ≤ 30 :=
  assign univ (fun i _ => hw i) total.le

end Bariz.Turkey.JMO2001.P3
