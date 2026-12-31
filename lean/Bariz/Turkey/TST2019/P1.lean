module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Order.Bounds.Defs
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Turkey Team Selection Test 2019, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1810172p12054756)

## Restatement

Each of $2019$ boxes contains $2019$ stones numbered from $1$ to $2019$,
with total mass $1$ kg in each box. We choose one stone from each box
so that all the chosen numbers are distinct. Find the largest $k$ such
that, regardless of the masses, there are at least $k$ ways to make
a choice of total mass at least $1$ kg.

## Solution

**Answer.** $2018!$.

Consider $n$ boxes with $n$ stones each. A choice is a permutation of
the $n$ labels. Group the $n!$ permutations by cyclically shifting all
labels by the same amount modulo $n$. In each group of $n$ choices,
every stone is used exactly once. Thus the total mass is $n$ kg, so
at least one choice has mass at least $1$ kg. This gives at least
$n!/n=(n-1)!$ choices.

For equality, in the first box let the first stone weigh $2/(n+1)$ kg
and all the others $1/(n+1)$ kg each. In every other box let all stones
weigh $1/n$ kg each. A choice has mass at least $1$ kg precisely when
the first stone of the first box is chosen. This leaves $(n-1)!$ choices.
$\square$
-/

namespace Bariz.Turkey.TST2019.P1

open Finset

public abbrev Weights (n : ℕ) := Fin n → Fin n → ℝ

variable {n : ℕ}

@[expose] public def Valid (w : Weights n) : Prop :=
  (∀ i j, 0 < w i j) ∧ ∀ i, ∑ j, w i j = 1

@[expose] public def mass (w : Weights n) (p : Equiv.Perm (Fin n)) := ∑ i, w i (p i)

@[expose] public noncomputable def count (w : Weights n) :=
  (univ.filter fun p => 1 ≤ mass w p).card

private noncomputable def hit (w : Weights n) (p : Equiv.Perm (Fin n)) : ℕ :=
  if 1 ≤ mass w p then 1 else 0

variable [NeZero n]

private def shift (p : Equiv.Perm (Fin n)) (s : Fin n) := Equiv.addLeft s * p

/-- Count every successful choice n times, once for each possible shift. -/
private lemma double_count (w : Weights n) :
    ∑ p : Equiv.Perm (Fin n), ∑ s, hit w (shift p s) = n * count w := by
  have total : ∑ p, hit w p = count w := by simp [hit, count, sum_boole]
  rw [sum_comm]
  calc
    _ = ∑ _s : Fin n, count w := by
      refine sum_congr rfl fun s _ => ?_
      exact (Equiv.sum_comp (Equiv.mulLeft (Equiv.addLeft s)) (hit w)).trans total
    _ = _ := by simp

/-- Every stone occurs once among the shifts of p. -/
private lemma one_shift (w : Weights n) (h : Valid w) (p : Equiv.Perm (Fin n)) :
    1 ≤ ∑ s, hit w (shift p s) := by
  have total : ∑ s, mass w (shift p s) = ∑ _s : Fin n, (1 : ℝ) := by
    unfold mass
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    exact (Equiv.sum_comp (Equiv.addRight (p i)) (w i)).trans (h.2 i)
  obtain ⟨s, hs, le⟩ := exists_le_of_sum_le univ_nonempty total.ge
  have success : hit w (shift p s) = 1 := ite_eq_left le
  exact success.ge.trans (single_le_sum (f := fun t => hit w (shift p t))
    (fun _ _ => Nat.zero_le _) hs)

private lemma lower (w : Weights n) (h : Valid w) : n.factorial ≤ n * count w := by
  rw [← double_count]
  have bound := sum_le_sum (s := univ) fun p _ => one_shift w h p
  simpa [Fintype.card_perm] using bound

private noncomputable def first (j : Fin n) : ℝ :=
  (1 + if j = 0 then 1 else 0) / (n + 1 : ℝ)

private noncomputable def exampleWeights (n : ℕ) [NeZero n] : Weights n :=
  fun i j => if i = 0 then first j else 1 / (n : ℝ)

private lemma uniform : ∑ _j : Fin n, (1 / (n : ℝ)) = 1 := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  simp [hn]

private lemma valid : Valid (exampleWeights n) := by
  have pos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  constructor
  · intro i j
    unfold exampleWeights first
    split_ifs <;> positivity
  · intro i
    by_cases hi : i = 0
    · simp only [exampleWeights, hi, ↓reduceIte, first,
        div_eq_mul_inv, ← sum_mul, sum_add_distrib]
      simp [mul_inv_cancel₀ (show (n : ℝ) + 1 ≠ 0 by positivity)]
    · simpa only [exampleWeights, ite_eq_right hi] using (uniform (n := n))

private lemma success (p : Equiv.Perm (Fin n)) :
    hit (exampleWeights n) p = if p 0 = 0 then 1 else 0 := by
  have pos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have diff (i : Fin n) : exampleWeights n i (p i) = 1 / (n : ℝ) +
      if i = 0 then first (p 0) - 1 / (n : ℝ) else 0 := by
    by_cases hi : i = 0 <;> simp [exampleWeights, hi]
  have value : mass (exampleWeights n) p = 1 + (first (p 0) - 1 / (n : ℝ)) := by
    unfold mass
    simp_rw [diff]
    rw [sum_add_distrib, uniform]
    simp
  unfold hit
  rw [value]
  congr 1
  apply propext
  rw [le_add_iff_nonneg_right, sub_nonneg, first, div_le_div_iff₀ pos (by positivity)]
  have one : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  by_cases h : p 0 = 0
  · rw [ite_eq_left h]
    exact iff_of_true (by linarith) h
  · rw [ite_eq_right h]
    exact iff_of_false (by linarith) h

/-- Exactly one shift takes the first box to label 0. -/
private lemma sharp : n * count (exampleWeights n) = n.factorial := by
  have once (p : Equiv.Perm (Fin n)) : ∑ s, hit (exampleWeights n) (shift p s) = 1 := by
    simp_rw [success]
    change (∑ s : Fin n, if s + p 0 = 0 then (1 : ℕ) else 0) = 1
    simp [eq_neg_iff_add_eq_zero.symm]
  rw [← double_count]
  simp [once, Fintype.card_perm]

public theorem minimum (k : ℕ) :
    IsLeast {m | ∃ w : Weights (k + 1), Valid w ∧ count w = m} k.factorial := by
  constructor
  · refine ⟨exampleWeights (k + 1), valid, ?_⟩
    exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k)
      ((sharp (n := k + 1)).trans (Nat.factorial_succ k))
  · rintro _ ⟨w, h, rfl⟩
    exact Nat.le_of_mul_le_mul_left ((Nat.factorial_succ k).symm.trans_le (lower w h))
      (Nat.succ_pos k)

public theorem solution :
    IsLeast {m | ∃ w : Weights 2019, Valid w ∧ count w = m} (Nat.factorial 2018) :=
  minimum 2018

end Bariz.Turkey.TST2019.P1
