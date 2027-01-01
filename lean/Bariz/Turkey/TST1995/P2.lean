module

public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin

/-!
# Turkey Team Selection Test 1995, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h417051p2350226)

## Restatement

Let $n$ be a positive integer. How many permutations $\sigma$ of
$\{1,\ldots,n\}$ satisfy $\sigma(j)\ge j$ for exactly two indices $j$?

## Solution

Call an index with $\sigma(j)\ge j$ a hit. To extend a permutation,
introduce a new smallest element $0$. Either make $0$ a fixed point
or replace one arrow $i\to\sigma(i)$ by $i\to0\to\sigma(i)$. These
give all permutations on $n+1$ elements exactly once, since we can
delete $0$ from its cycle.

The new element is a hit. We lose an old hit precisely when we
split an arrow starting at one. Thus if there are $k$ hits, $k$
extensions keep the number unchanged and $n+1-k$ raise it by one.

There is always at least one hit, and just one permutation with a
single hit, by induction starting from $n=1$. If $a_n$ counts
permutations with two hits, we get
$$
a_1=0,\qquad a_{n+1}=2a_n+n.
$$
Hence $a_{n+1}+n+2=2(a_n+n+1)$, giving
$a_n=2^n-n-1$. $\square$
-/

namespace Bariz.Turkey.TST1995.P2

open Equiv Finset

variable {n : ℕ}

public def hits (σ : Perm (Fin n)) : ℕ := #{i | i ≤ σ i}

private lemma asSum (σ : Perm (Fin n)) :
    hits σ = ∑ i, if i ≤ σ i then 1 else 0 := by
  simp [hits, sum_boole]

private abbrev extendBy (σ : Perm (Fin n)) (p : Fin (n + 1)) :=
  Perm.decomposeFin.symm (p, σ)

private lemma fixed (σ : Perm (Fin n)) : hits (extendBy σ 0) = hits σ + 1 := by
  rw [asSum, asSum, Fin.sum_univ_succ]
  simp [extendBy, add_comm]

private lemma insertAfter (σ : Perm (Fin n)) (i : Fin n) :
    hits (extendBy σ (σ i).succ) + (if i ≤ σ i then 1 else 0) = hits σ + 1 := by
  let τ := extendBy σ (σ i).succ
  have all (j : Fin n) :
      (if j.succ ≤ τ j.succ then 1 else 0 : ℕ) +
        (if i = j then (if i ≤ σ i then 1 else 0) else 0) =
        if j ≤ σ j then 1 else 0 := by
    by_cases h : j = i
    · subst j
      simp [τ, extendBy]
    have ne : (σ j).succ ≠ (σ i).succ := by simpa using h
    simp [τ, extendBy, swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) ne, Ne.symm h]
  have s := sum_congr (s₁ := univ) rfl (fun j _ => all j)
  rw [sum_add_distrib, sum_ite_eq, ite_eq_left (mem_univ i)] at s
  rw [asSum, asSum, Fin.sum_univ_succ, ite_eq_left (Fin.zero_le _)]
  change 1 + (∑ j : Fin n, if j.succ ≤ τ j.succ then 1 else 0) + _ = _
  omega

private lemma countExtensions (σ : Perm (Fin n)) (k : ℕ) :
    #{p | hits (extendBy σ p) = k} =
      (if hits σ = k then hits σ else 0) +
      (if hits σ + 1 = k then n + 1 - hits σ else 0) := by
  let f := fun p => if hits (extendBy σ p) = k then 1 else (0 : ℕ)
  have atIndex (i : Fin n) : f (σ i).succ =
      if i ≤ σ i then (if hits σ = k then 1 else 0) else
        (if hits σ + 1 = k then 1 else 0) := by
    have h := insertAfter σ i
    unfold f
    by_cases hi : i ≤ σ i
    · rw [ite_eq_left hi] at h ⊢
      rw [Nat.add_right_cancel h]
    rw [ite_eq_right hi, add_zero] at h
    rw [ite_eq_right hi, h]
  have complement : #{i | ¬i ≤ σ i} + hits σ = n := by
    rw [add_comm, hits, card_filter_add_card_filter_not, card_univ, Fintype.card_fin]
  calc
    _ = ∑ p, f p := by simp [f, sum_boole]
    _ = f 0 + ∑ i, f (σ i).succ := by
      rw [Fin.sum_univ_succ, Equiv.sum_comp σ (fun i => f i.succ)]
    _ = _ := by
      simp only [atIndex]
      rw [sum_ite]
      simp only [sum_const, smul_eq_mul, f, fixed]
      unfold hits at *
      split_ifs <;> simp only [mul_zero, mul_one] <;> omega

private def count (n k : ℕ) := #{σ : Perm (Fin n) | hits σ = k}

private lemma recurrence (k : ℕ) :
    count (n + 1) (k + 1) = (k + 1) * count n (k + 1) + (n + 1 - k) * count n k := by
  let g := fun σ : Perm (Fin (n + 1)) => if hits σ = k + 1 then 1 else (0 : ℕ)
  calc
    _ = ∑ σ, g σ := by simp [count, g, sum_boole]
    _ = ∑ σ : Perm (Fin n), #{p | hits (extendBy σ p) = k + 1} := by
      rw [← Equiv.sum_comp Perm.decomposeFin.symm g, Fintype.sum_prod_type_right]
      simp [g, extendBy, sum_boole]
    _ = ∑ σ : Perm (Fin n), ((k + 1) * (if hits σ = k + 1 then 1 else 0) +
        (n + 1 - k) * (if hits σ = k then 1 else 0)) := by
      apply sum_congr rfl
      intro σ _
      rw [countExtensions]
      split_ifs <;> simp only [mul_zero, mul_one] <;> omega
    _ = _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum]; simp [sum_boole, count]

private lemma counts (m : ℕ) :
    count (m + 1) 1 = 1 ∧ count (m + 1) 2 + (m + 1) + 1 = 2 ^ (m + 1) := by
  induction m with
  | zero =>
    have base : count 0 0 = 1 := by simp [count, hits]
    have none (k : ℕ) : count 0 (k + 1) = 0 := by simp [count, hits]
    rw [recurrence 0, recurrence 1, base, none 0, none 1]
    decide
  | succ m ih =>
    have prev := ih.2
    have pos : count (m + 1) 0 = 0 := by
      unfold count
      rw [card_eq_zero, filter_eq_empty_iff]
      intro σ _
      exact (card_pos.mpr ⟨0, mem_filter.mpr ⟨mem_univ _, Fin.zero_le (σ 0)⟩⟩).ne'
    rw [recurrence 0, recurrence 1, ih.1, pos, pow_succ 2 (m + 1)]
    constructor
    · simp
    change 2 * count (m + 1) 2 + (m + 1 + 1 - 1) * 1 + _ + 1 = _
    rw [← prev]
    omega

public theorem solution (n : ℕ) (hn : 0 < n) :
    #{σ : Perm (Fin n) | hits σ = 2} = 2 ^ n - n - 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  change count (m + 1) 2 = _
  have := (counts m).2
  omega

end Bariz.Turkey.TST1995.P2
