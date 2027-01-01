module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Data.Nat.Choose.Sum

/-!
# Turkey Team Selection Test 1991, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h396484p2204803)

## Restatement

Each of $p$ passengers independently chooses one of $n\ge1$ train
wagons with equal probability. Find the probability that every
wagon has at least one passenger.

## Solution

There are $n^p$ equally likely assignments. If we specify $j$
wagons that must be empty, the passengers have $(n-j)^p$
assignments to the remaining wagons. By inclusion–exclusion the
required probability is
$$
\frac1{n^p}\sum_{j=0}^n(-1)^j\binom nj(n-j)^p.
$$
Indeed, an assignment with $r$ empty wagons occurs in the sum
with total weight $\sum_{j=0}^r(-1)^j\binom rj=(1-1)^r$.
This is $1$ if $r=0$ and $0$ otherwise. $\square$
-/

namespace Bariz.Turkey.TST1991.P5

open Finset

variable {n p : ℕ}

private def emptyWagon (p : ℕ) (j : Fin n) : Finset (Fin p → Fin n) :=
  {f | ∀ i, f i ≠ j}

private lemma mem_all {α : Type} [DecidableEq α] [Fintype α] (s : Finset (Fin n))
    (A : Fin n → Finset α) (f : α) : f ∈ s.inf A ↔ ∀ j ∈ s, f ∈ A j := by
  simp only [← singleton_subset_iff, Finset.le_inf_iff]

private lemma avoid (p : ℕ) (s : Finset (Fin n)) :
    #(s.inf (emptyWagon p)) = (n - #s) ^ p := by
  have allowed (f : Fin p → Fin n) : f ∈ s.inf (emptyWagon p) ↔ ∀ i, f i ∈ sᶜ := by
    simp only [mem_all, emptyWagon, mem_filter, mem_univ, true_and, mem_compl]
    exact ⟨fun h i hi => h _ hi i rfl, fun h j hj i eq => h i (eq ▸ hj)⟩
  have count : #(univ : Finset (Fin p → ↥sᶜ)) = (n - #s) ^ p := by
    rw [card_univ, Fintype.card_fun, Fintype.card_coe, card_compl,
      Fintype.card_fin, Fintype.card_fin]
  rw [← count]
  refine card_bij (fun f hf i => ⟨f i, (allowed f).mp hf i⟩) (fun _ _ => mem_univ _) ?_ ?_
  · intro f hf g hg h
    exact funext fun i => congrArg Subtype.val (congrFun h i)
  · intro g _
    exact ⟨fun i => g i, (allowed _).mpr (fun i => (g i).property), rfl⟩

open scoped Classical in
@[expose] public def full (p n : ℕ) : Finset (Fin p → Fin n) :=
  {f | Function.Surjective f}

private lemma assignments (p n : ℕ) :
    (#(full p n) : ℤ) =
      ∑ j ∈ range (n + 1), (n.choose j : ℤ) * ((-1) ^ j * ((n - j : ℕ) : ℤ) ^ p) := by
  classical
  have all : full p n = univ.inf fun j : Fin n => (emptyWagon p j)ᶜ := by
    ext f
    unfold full
    rw [mem_filter]
    simp [Function.Surjective, mem_all, emptyWagon]
  rw [all, inclusion_exclusion_card_inf_compl]
  simp only [avoid, Nat.cast_pow]
  have h := sum_powerset_apply_card
    (fun j => (-1 : ℤ) ^ j * ((n - j : ℕ) : ℤ) ^ p) (x := (univ : Finset (Fin n)))
  simpa only [card_univ, Fintype.card_fin, nsmul_eq_mul] using h

public theorem solution (p n : ℕ) (_hn : 0 < n) :
    (#(full p n) : ℚ) / Fintype.card (Fin p → Fin n) =
      (1 / (n : ℚ) ^ p) * ∑ j ∈ range (n + 1),
        (n.choose j : ℚ) * ((-1) ^ j * ((n - j : ℕ) : ℚ) ^ p) := by
  have h := congrArg (fun z : ℤ => (z : ℚ)) (assignments p n)
  push_cast at h
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, h,
    one_div, div_eq_mul_inv, mul_comm]

end Bariz.Turkey.TST1991.P5
