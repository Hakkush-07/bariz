module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Finsupp.Order

/-!
# Turkey Mathematical Olympiad 1996, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h421465p2381046)

## Restatement

Let $(A_k)_{k\ge1}$ and $(a_k)_{k\ge1}$ be sequences of positive integers.
Suppose each positive integer $x$ has a unique representation
$$
x=\sum_{k=1}^N A_k x_k,\qquad 0\le x_k\le a_k,\qquad x_N\ne0,
$$
where $N$ is positive and the digits $x_k$ are integers. Prove that

(a) some $A_k$ equals $1$,

(b) $A_k=A_j$ if and only if $k=j$,

(c) if $A_k\le A_j$ then $A_k\mid A_j$.

## Solution

(a) Each weight used in the representation of $1$ must be $1$.

(b) The representation consisting of a single $1$ at position $k$
represents $A_k$. Uniqueness makes all these weights distinct.

(c) Fix $k$, write $A=A_k$, and let $d(x)$ be the digit at position $k$,
with $d(0)=0$. If $d(x)<a_k$, then $d(x+A)=d(x)+1$. If $d(x)=a_k$,
then $d(x+A)=0$, since otherwise removing a unit at position $k$ from
$x+A$ would give a different representation of $x$. Thus $d$ is constant
on each block
$$
qA,\ qA+1,\ \ldots,\ qA+A-1,
$$
as it is zero on the first block and follows the same rule in each column.

Suppose $A_j=qA+r$ with $q\ge1$ and $0<r<A$. Then $d(qA)=d(A_j)=0$,
so the preceding block has digit $a_k>0$. The representation of $qA$
cannot use any weight $A_i<A$. Indeed, removing one such weight would
give a number in the preceding block with digit zero.

Now $r$ uses only weights smaller than $A$, so the representations of
$qA$ and $r$ have disjoint supports and can be added. Neither uses $A_j$,
contradicting the unique representation of $A_j$ from (b). $\square$

## Formalization

We number the positions from zero and pad a finite digit string with zeros.
A nonzero finitely supported string determines its original length uniquely
by the last nonzero position.
-/

namespace Bariz.Turkey.MO1996.P1

open Finsupp

public noncomputable def value (A : ℕ → ℕ) (s : ℕ →₀ ℕ) : ℕ :=
  s.sum (fun i b ↦ A i * b)

variable {A a : ℕ → ℕ}

private lemma add_value (s t : ℕ →₀ ℕ) :
    value A (s + t) = value A s + value A t :=
  sum_add_index' (fun _ ↦ Nat.mul_zero _) (fun _ _ _ ↦ Nat.mul_add _ _ _)

private lemma unit_value (i : ℕ) : value A (single i 1) = A i := by
  unfold value
  rw [sum_single_index (h := fun i b ↦ A i * b) (Nat.mul_zero _), Nat.mul_one]

private lemma peel {s : ℕ →₀ ℕ} {i : ℕ} (h : s i ≠ 0) :
    ∃ t, s = t + single i 1 := by
  obtain ⟨t, e⟩ := exists_add_of_le (show single i 1 ≤ s from single_le_iff.mpr (by omega))
  exact ⟨t, by rw [e, add_comm]⟩

private lemma used {s : ℕ →₀ ℕ} {i : ℕ} (h : s i ≠ 0) : A i ≤ value A s := by
  obtain ⟨t, rfl⟩ := peel h
  rw [add_value, unit_value]
  omega

private structure Digits (A a : ℕ → ℕ) where
  repr : ℕ → ℕ →₀ ℕ
  bound : ∀ n i, repr n i ≤ a i
  total : ∀ n, value A (repr n) = n
  unique : ∀ n s, (∀ i, s i ≤ a i) → value A s = n → repr n = s

private lemma Digits.small (D : Digits A a) {n k : ℕ} (h : n < A k) : D.repr n k = 0 := by
  by_contra ne
  have e := used (A := A) ne
  rw [D.total] at e
  omega

private lemma Digits.unit (D : Digits A a) (ha : ∀ i, 0 < a i) (j : ℕ) :
    D.repr (A j) = single j 1 := by
  refine D.unique _ _ (fun i ↦ ?_) (unit_value j)
  by_cases h : i = j
  · subst i
    rw [single_eq_same]
    exact ha j
  · rw [single_eq_of_ne h]
    exact Nat.zero_le _

private lemma Digits.remove (D : Digits A a) {n i : ℕ} (h : D.repr n i ≠ 0) :
    D.repr n = D.repr (n - A i) + single i 1 := by
  obtain ⟨t, e⟩ := peel h
  have b (k : ℕ) : t k ≤ a k := by
    have u := D.bound n k
    rw [e, Finsupp.add_apply] at u
    omega
  have v := D.total n
  rw [e, add_value, unit_value] at v
  rw [D.unique (n - A i) t b (by omega)]
  exact e

private lemma Digits.next (D : Digits A a) (n k : ℕ) :
    D.repr (n + A k) k = if D.repr n k < a k then D.repr n k + 1 else 0 := by
  split
  · next h =>
      have b (i : ℕ) : (D.repr n + single k 1 : ℕ →₀ ℕ) i ≤ a i := by
        rw [Finsupp.add_apply]
        by_cases e : i = k
        · subst i
          rw [single_eq_same]
          exact h
        · rw [single_eq_of_ne e, add_zero]
          exact D.bound _ _
      rw [D.unique (n + A k) _ b (by rw [add_value, D.total, unit_value]),
        Finsupp.add_apply, single_eq_same]
  · next h =>
      by_contra ne
      have b := D.bound (n + A k) k
      rw [D.remove ne, Finsupp.add_apply, Nat.add_sub_cancel, single_eq_same] at b
      omega

private lemma Digits.block (D : Digits A a) {k r : ℕ} (h : r < A k) (q : ℕ) :
    D.repr (q * A k + r) k = D.repr (q * A k) k := by
  induction q with
  | zero =>
    rw [zero_mul, zero_add, D.small h, D.small (by omega : 0 < A k)]
  | succ q ih =>
    rw [Nat.succ_mul, add_right_comm, D.next, D.next (q * A k), ih]

private lemma Digits.no_small (D : Digits A a) (hA : ∀ i, 0 < A i)
    (ha : ∀ i, 0 < a i) {q k : ℕ} (hq : 0 < q) (z : D.repr (q * A k) k = 0)
    {i : ℕ} (lt : A i < A k) : D.repr (q * A k) i = 0 := by
  by_contra ne
  have ki : k ≠ i := by rintro rfl; omega
  have e := congrArg (fun s : ℕ →₀ ℕ ↦ s k) (D.remove ne)
  rw [z, Finsupp.add_apply, single_eq_of_ne ki, add_zero] at e
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  rw [Nat.succ_mul, Nat.add_sub_assoc lt.le, D.block (Nat.sub_lt (hA k) (hA i))] at e
  rw [Nat.succ_mul, D.next, ← e, ite_eq_left (ha k)] at z
  omega

private lemma Digits.divides (D : Digits A a) (hA : ∀ i, 0 < A i)
    (ha : ∀ i, 0 < a i) {k j : ℕ} (h : A k ≤ A j) : A k ∣ A j := by
  by_contra ne
  have kj : k ≠ j := by rintro rfl; exact ne (dvd_refl _)
  let q := A j / A k
  let r := A j % A k
  have eq : q * A k + r = A j := by rw [mul_comm]; exact Nat.div_add_mod _ _
  have hr : r < A k := Nat.mod_lt _ (hA k)
  have pos : r ≠ 0 := fun z ↦ ne (Nat.dvd_of_mod_eq_zero z)
  have zero : D.repr (q * A k) k = 0 := by
    rw [← D.block hr, eq, D.unit ha, single_eq_of_ne kj]
  have b (i : ℕ) : (D.repr (q * A k) + D.repr r) i ≤ a i := by
    rw [Finsupp.add_apply]
    by_cases lt : A i < A k
    · rw [D.no_small hA ha (Nat.div_pos h (hA k)) zero lt, zero_add]
      exact D.bound _ _
    · rw [D.small (by omega : r < A i), add_zero]
      exact D.bound _ _
  have e := D.unique (A j) _ b (by rw [add_value, D.total, D.total, eq])
  have u := congrArg (fun s : ℕ →₀ ℕ ↦ s j) e
  rw [D.unit ha, single_eq_same, Finsupp.add_apply, D.small (by omega : q * A k < A j),
    D.small (by omega : r < A j)] at u
  omega

public theorem solution (A a : ℕ → ℕ) (hA : ∀ i, 0 < A i) (ha : ∀ i, 0 < a i)
    (h : ∀ n : ℕ, 0 < n → ∃! s : ℕ →₀ ℕ, (∀ i, s i ≤ a i) ∧ value A s = n) :
    (∃ k, A k = 1) ∧ (∀ k j, A k = A j ↔ k = j) ∧
      (∀ k j, A k ≤ A j → A k ∣ A j) := by
  have all (n : ℕ) : ∃! s : ℕ →₀ ℕ, (∀ i, s i ≤ a i) ∧ value A s = n := by
    by_cases hn : n = 0
    · subst n
      refine ⟨0, ⟨by simp, sum_zero_index⟩, fun s hs ↦ ?_⟩
      ext i
      by_contra ne
      have b := used (A := A) ne
      rw [hs.2] at b
      exact (hA i).not_ge b
    · exact h n (by omega)
  let D : Digits A a :=
    { repr := fun n ↦ (all n).exists.choose
      bound := fun n ↦ (all n).exists.choose_spec.1
      total := fun n ↦ (all n).exists.choose_spec.2
      unique := fun n _ b v ↦ (all n).unique (all n).exists.choose_spec ⟨b, v⟩ }
  refine ⟨?_, ?_, fun _ _ ↦ D.divides hA ha⟩
  · have ne : D.repr 1 ≠ 0 := by
      intro z
      have e := D.total 1
      rw [z, value, sum_zero_index] at e
      omega
    obtain ⟨k, hk⟩ := support_nonempty_iff.mpr ne
    have b := used (A := A) (mem_support_iff.mp hk)
    rw [D.total] at b
    exact ⟨k, Nat.le_antisymm b (hA k)⟩
  · intro k j
    refine ⟨fun e ↦ ?_, congrArg A⟩
    have eq := congrArg D.repr e
    rw [D.unit ha, D.unit ha, single_eq_single_iff] at eq
    omega

end Bariz.Turkey.MO1996.P1
