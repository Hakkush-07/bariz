module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Set.Finite.Basic

import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.Ring

/-!
# Junior Balkan Mathematical Olympiad Shortlist 2025, N3

Proposed by Hakan Karakuş, Türkiye.
[Problem on AoPS](https://artofproblemsolving.com/community/c6h3851154p38411732) ·
[Author's solution](https://hakan-karakus.com/problems#2025-jbmo-shortlist-n3)

A set $S$ of positive integers is called *nice* if $\frac{a+b}{a-b}$ is an
integer for every pair of distinct elements $a,b\in S$. Prove that for every
positive integer $n$ there are infinitely many nice sets with $n$ elements.

## Solution

Start with any finite nice set $S$. Adjoin $0$ and shift every element by a
positive common multiple $t$ of the elements of $S$. This gives
$$
T=\{t\}\cup\{t+a:a\in S\}.
$$
For instance, $S=\{2,6\}$ and $t=6$ give $T=\{6,8,12\}$. The shift works
even though the difference $6-2=4$ does not divide $6$.

To see why, take distinct $a,b\in S\cup\{0\}$, swapping them if needed so
that $a\in S$. We have $a-b\mid a+b$ by niceness when $b\in S$, and this
also holds when $b=0$. Consequently
$$
a-b\mid (a+b)+(a-b)=2a.
$$
Since $a\mid t$, we get $a-b\mid 2t$. The translated pair has the same
difference $a-b$ and sum $2t+a+b$, so $T$ is nice.

The new set has one more element than $S$, and its least element is $t$.
Taking all positive multiples of $\operatorname{lcm}(S)$ therefore gives
infinitely many distinct sets of the new size. Starting with the empty set,
whose LCM is $1$, gives all positive sizes by induction.
-/

open Finset

namespace Bariz.International.JBMOShortlist2025.N3

/-- We use integer divisibility so both orders of a distinct pair are allowed. -/
@[expose] public def Nice (S : Finset ℕ) : Prop :=
  (∀ a ∈ S, 0 < a) ∧
    ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a : ℤ) - b ∣ (a : ℤ) + b

/-- Adjoin zero and translate the resulting set by t. -/
@[expose] public def extend (S : Finset ℕ) (t : ℕ) : Finset ℕ :=
  (insert 0 S).image (fun a => t + a)

variable {S : Finset ℕ} {a b t : ℕ}

public theorem Nice.card_extend (h : Nice S) (t : ℕ) : (extend S t).card = S.card + 1 := by
  have zero : 0 ∉ S := fun mem => (lt_irrefl 0) (h.1 0 mem)
  rw [extend, card_image_of_injective _ (fun _ _ eq => Nat.add_left_cancel eq),
    card_insert_of_notMem zero]

lemma least_extend (S : Finset ℕ) (t : ℕ) : IsLeast (extend S t : Set ℕ) t := by
  constructor
  · exact mem_image.mpr ⟨0, mem_insert_self .., Nat.add_zero t⟩
  · intro x hx
    obtain ⟨a, _, rfl⟩ := mem_image.mp hx
    exact Nat.le_add_right t a

/-- It suffices that a divides the shift. The old difference divides both
a+b and a−b, hence also 2a and therefore 2t. -/
lemma Nice.shifted_pair (h : Nice S) (ha : a ∈ S) (hb : b ∈ insert 0 S)
    (ne : a ≠ b) (multiple : a ∣ t) :
    ((t + a : ℕ) : ℤ) - (t + b : ℕ) ∣ ((t + a : ℕ) : ℤ) + (t + b : ℕ) := by
  have pair : (a : ℤ) - b ∣ (a : ℤ) + b := by
    rcases mem_insert.mp hb with rfl | hb
    · simp
    · exact h.2 a ha b hb ne
  have twice : (a : ℤ) - b ∣ 2 * (a : ℤ) := by
    rw [show 2 * (a : ℤ) = (a + b) + (a - b) by ring]
    exact dvd_add pair (dvd_refl _)
  have shift := twice.trans (mul_dvd_mul_left 2 (Int.natCast_dvd_natCast.mpr multiple))
  rw [Nat.cast_add, Nat.cast_add, add_sub_add_left_eq_sub, add_add_add_comm, ← two_mul]
  exact dvd_add shift pair

/-- Every positive common multiple of the elements of S gives a nice extension. -/
public theorem Nice.extend_by_multiple (h : Nice S) (ht : 0 < t)
    (multiple : ∀ a ∈ S, a ∣ t) : Nice (extend S t) := by
  constructor
  · intro x hx
    obtain ⟨a, _, rfl⟩ := mem_image.mp hx
    exact ht.trans_le (Nat.le_add_right t a)
  · intro x hx y hy ne
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
    have diff : a ≠ b := fun eq => ne (congrArg (t + ·) eq)
    rcases mem_insert.mp ha with zero | mem
    · have mem := (mem_insert.mp hb).resolve_left (fun eq => diff (zero.trans eq.symm))
      rw [← neg_sub, neg_dvd, add_comm ((t + a : ℕ) : ℤ)]
      exact h.shifted_pair mem ha diff.symm (multiple b mem)
    · exact h.shifted_pair mem hb diff (multiple a mem)

/-- Different positive multiples of the LCM give different least elements. -/
lemma Nice.many_extensions (h : Nice S) :
    {T : Finset ℕ | Nice T ∧ T.card = S.card + 1}.Infinite := by
  let M := S.lcm id
  have pos : 0 < M :=
    Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun a ha => (h.1 a ha).ne')
  let family (k : ℕ) := extend S ((k + 1) * M)
  have inj : Function.Injective family := by
    intro i j eq
    have least : IsLeast (family i : Set ℕ) ((i + 1) * M) := least_extend S _
    rw [eq] at least
    have same : (i + 1) * M = (j + 1) * M := least.unique (least_extend S _)
    exact Nat.succ.inj (Nat.mul_right_cancel pos same)
  apply Set.infinite_of_injective_forall_mem inj
  intro k
  refine ⟨h.extend_by_multiple (Nat.mul_pos (Nat.succ_pos k) pos) ?_, h.card_extend _⟩
  intro a ha
  have divides : a ∣ M := dvd_lcm (f := id) ha
  exact dvd_mul_of_dvd_right divides _

public theorem solution (n : ℕ) (hn : 0 < n) :
    {S : Finset ℕ | Nice S ∧ S.card = n}.Infinite := by
  change 1 ≤ n at hn
  induction n, hn using Nat.le_induction with
  | base =>
    have empty : Nice ∅ := by simp [Nice]
    simpa using empty.many_extensions
  | succ n _ ih =>
    obtain ⟨S, nice, size⟩ := ih.nonempty
    rw [← size]
    exact nice.many_extensions

end Bariz.International.JBMOShortlist2025.N3
