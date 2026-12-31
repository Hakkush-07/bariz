module

public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2023, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3041964p27390011)

## Restatement

Let $k$ be a positive integer and $S$ a family of $k$-element sets.
For any two distinct members $A,B$ of $S$, their symmetric difference
$$
A\triangle B=(A\setminus B)\cup(B\setminus A)
$$
also belongs to $S$. Find all possible values of $k$ when $|S|=1023$
and when $|S|=2023$.

## Solution

Adjoin the empty set and call the new family $F$. Fix an element $x$ of
some member $A$. The map $B\mapsto A\triangle B$ pairs each set containing
$x$ with one missing $x$. The sets missing $x$ are themselves closed under
symmetric difference. Thus we can keep halving the family until only the
empty set remains. Hence $|F|$ is a power of two, ruling out $2024$.

Suppose $|F|=2^{d+1}$. Each element of the union occurs in precisely $2^d$
sets. Counting incidences shows that $2^d$ divides $(2^{d+1}-1)k$, so it
divides $k$.

Conversely, let $k=2^dm$. Take $m$ labelled copies of each subset of a
$(d+1)$-element set. For each nonempty subset $A$, form the set $S_A$ of
all copies of subsets meeting $A$ in an odd number of elements. Toggling
one fixed element of $A$ pairs up the subsets of opposite parity. Thus
$|S_A|=2^dm$. Also $S_A\triangle S_B=S_{A\triangle B}$ by parity, so the
sets are distinct and give the required family.

For $1023=2^{10}-1$ we obtain exactly the positive multiples of $512$.
For $2023$ there is no solution. $\square$
-/

namespace Bariz.Turkey.TST2023.P4

open Finset
open scoped symmDiff

@[expose] public def Possible (k n : ℕ) : Prop :=
  ∃ (α : Type) (_ : DecidableEq α) (S : Finset (Finset α)), S.card = n ∧
    (∀ A ∈ S, A.card = k) ∧ ∀ A ∈ S, ∀ B ∈ S, A ≠ B → A ∆ B ∈ S

variable {α : Type} [DecidableEq α] {F : Finset (Finset α)} {k n d : ℕ}

structure Closed (F : Finset (Finset α)) : Prop where
  empty : ∅ ∈ F
  add : ∀ A ∈ F, ∀ B ∈ F, A ∆ B ∈ F

lemma Closed.split (h : Closed F) {x : α} {A : Finset α} (ha : A ∈ F) (hx : x ∈ A) :
    (F.filter (x ∈ ·)).card = (F.filter (x ∉ ·)).card := by
  refine card_bij' (fun B _ => A ∆ B) (fun B _ => A ∆ B) ?_ ?_
    (fun _ _ => symmDiff_symmDiff_cancel_left _ _) (fun _ _ => symmDiff_symmDiff_cancel_left _ _)
  · intro B hb
    obtain ⟨b, xb⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨h.add A ha B b, by simp [mem_symmDiff, hx, xb]⟩
  · intro B hb
    obtain ⟨b, xb⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨h.add A ha B b, by simp [mem_symmDiff, hx, xb]⟩

lemma Closed.power {F : Finset (Finset α)} (h : Closed F) : ∃ r : ℕ, F.card = 2 ^ r := by
  by_cases H : ∀ A ∈ F, A = ∅
  · refine ⟨0, card_eq_one.mpr ⟨∅, ?_⟩⟩
    ext A
    exact ⟨fun ha => mem_singleton.mpr (H A ha), fun ha => (mem_singleton.mp ha).symm ▸ h.empty⟩
  push Not at H
  obtain ⟨A, ha, a⟩ := H
  obtain ⟨x, hx⟩ := a
  let G := F.filter (x ∉ ·)
  have g : Closed G := by
    refine ⟨mem_filter.mpr ⟨h.empty, notMem_empty _⟩, ?_⟩
    intro B hb C hc
    obtain ⟨b, xb⟩ := mem_filter.mp hb
    obtain ⟨c, xc⟩ := mem_filter.mp hc
    exact mem_filter.mpr ⟨h.add B b C c, by simp [mem_symmDiff, xb, xc]⟩
  have sum : G.card + G.card = F.card := by
    have t := card_filter_add_card_filter_not (s := F) (x ∈ ·)
    rwa [h.split ha hx] at t
  have smaller : G.card < F.card := by have := card_pos.mpr ⟨_, g.empty⟩; omega
  obtain ⟨r, hr⟩ := Closed.power g
  exact ⟨r + 1, by rw [pow_succ, ← hr]; omega⟩
termination_by F.card
decreasing_by exact smaller

lemma adjoin (hk : 0 < k) (h : Possible k n) :
    ∃ (β : Type) (_ : DecidableEq β) (G : Finset (Finset β)), Closed G ∧
      G.card = n + 1 ∧ ∑ A ∈ G, A.card = n * k := by
  obtain ⟨β, inst, S, size, uniform, join⟩ := h
  have ne : ∅ ∉ S := by
    intro e
    have := uniform _ e
    simp only [card_empty] at this
    omega
  refine ⟨β, inst, insert ∅ S, ⟨mem_insert_self .., ?_⟩, by rw [card_insert_of_notMem ne, size],
    ?_⟩
  · intro A ha B hb
    rcases mem_insert.mp ha with rfl | ha
    · rw [show (∅ : Finset β) ∆ B = B from bot_symmDiff B]
      exact hb
    rcases mem_insert.mp hb with rfl | hb
    · rw [show A ∆ (∅ : Finset β) = A from symmDiff_bot A]
      exact mem_insert_of_mem ha
    by_cases eq : A = B
    · simp [eq]
    · exact mem_insert_of_mem (join _ ha _ hb eq)
  · rw [sum_insert ne, card_empty, zero_add, sum_congr rfl uniform, sum_const, size,
      nsmul_eq_mul, Nat.cast_id]

lemma necessary (hk : 0 < k) (h : Possible k (2 ^ (d + 1) - 1)) : 2 ^ d ∣ k := by
  obtain ⟨β, inst, G, g, size, count⟩ := adjoin hk h
  let U := G.biUnion id
  have freq (x : β) (hx : x ∈ U) : (G.filter (x ∈ ·)).card = 2 ^ d := by
    obtain ⟨A, ha, a⟩ := mem_biUnion.mp hx
    have b := g.split ha (show x ∈ A from a)
    have c := card_filter_add_card_filter_not (s := G) (x ∈ ·)
    have : 0 < 2 ^ d := Nat.two_pow_pos d
    rw [pow_succ] at size
    omega
  have eq : (2 ^ (d + 1) - 1) * k = U.card * 2 ^ d := by
    calc
      _ = ∑ A ∈ G, ∑ x ∈ U, if x ∈ A then 1 else 0 := by
        rw [← count]
        apply sum_congr rfl
        intro A ha
        have sub : A ⊆ U := fun x hx => mem_biUnion.mpr ⟨A, ha, hx⟩
        rw [sum_ite_mem, inter_eq_right.mpr sub]
        simp
      _ = ∑ x ∈ U, (G.filter (x ∈ ·)).card := by rw [sum_comm]; simp only [card_filter]
      _ = _ := by rw [sum_congr rfl freq, sum_const, nsmul_eq_mul, Nat.cast_id]
  have e : (2 ^ (d + 1) - 1) * k + k = 2 ^ (d + 1) * k := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (Nat.two_pow_pos _)]
  rw [eq, pow_succ, mul_assoc] at e
  exact (Nat.dvd_add_right (dvd_mul_left _ _)).mp (e.symm ▸ dvd_mul_right _ _)

/-! ### A family from the parity of intersections -/

def meetsOdd (A B : Finset α) := (A ∩ B).card % 2 = 1

instance (A B : Finset α) : Decidable (meetsOdd A B) :=
  inferInstanceAs (Decidable ((A ∩ B).card % 2 = 1))

lemma parity (A B C : Finset α) :
    meetsOdd (A ∆ B) C ↔
      meetsOdd A C ∧ ¬meetsOdd B C ∨ meetsOdd B C ∧ ¬meetsOdd A C := by
  have distrib : (A ∆ B) ∩ C = (A ∩ C) ∆ (B ∩ C) :=
    inf_symmDiff_distrib_right A B C
  have cnt (S T : Finset α) : (S ∆ T).card + 2 * (S ∩ T).card = S.card + T.card := by
    have dis : Disjoint (S \ T) (T \ S) :=
      disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 (mem_sdiff.mp h').1
    rw [Finset.symmDiff_def, card_union_of_disjoint dis]
    have e := card_sdiff_add_card_inter T S
    have := card_sdiff_add_card_inter S T
    rw [inter_comm T] at e
    omega
  unfold meetsOdd
  rw [distrib]
  have eq := cnt (A ∩ C) (B ∩ C)
  omega

variable [Fintype α]

def block (m : ℕ) (A : Finset α) : Finset (Finset α × Fin m) :=
  (univ.filter fun B => meetsOdd B A) ×ˢ univ

lemma add_block (m : ℕ) (A B : Finset α) : block m (A ∆ B) = block m A ∆ block m B := by
  have flip (C D : Finset α) : meetsOdd C D ↔ meetsOdd D C := by
    unfold meetsOdd
    rw [inter_comm]
  ext ⟨C, i⟩
  simp only [block, mem_product, mem_univ, mem_filter, true_and, and_true, mem_symmDiff]
  rw [flip C (A ∆ B), parity, flip A C, flip B C]

lemma block_size (m : ℕ) {A : Finset (Fin (d + 1))} (hA : A ≠ ∅) :
    (block m A).card = 2 ^ d * m := by
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr hA
  have hx' : meetsOdd {x} A := by simp [meetsOdd, hx]
  let U := (univ : Finset (Finset (Fin (d + 1))))
  have split : (U.filter (meetsOdd · A)).card = (U.filter (fun B => ¬meetsOdd B A)).card := by
    refine card_bij' (fun B _ => {x} ∆ B) (fun B _ => {x} ∆ B) ?_ ?_
      (fun _ _ => symmDiff_symmDiff_cancel_left _ _) (fun _ _ => symmDiff_symmDiff_cancel_left _ _)
    · intro B h
      exact mem_filter.mpr ⟨mem_univ _, by simp [parity, hx', (mem_filter.mp h).2]⟩
    · intro B h
      exact mem_filter.mpr ⟨mem_univ _, by simp [parity, hx', (mem_filter.mp h).2]⟩
  have total := card_filter_add_card_filter_not (s := U) (meetsOdd · A)
  have size : U.card = 2 ^ d * 2 := by simp [U, pow_succ]
  rw [block, card_product, card_univ, Fintype.card_fin]
  exact congrArg (· * m) (show (U.filter (meetsOdd · A)).card = 2 ^ d by omega)

lemma sufficient (hk : 0 < k) (div : 2 ^ d ∣ k) : Possible k (2 ^ (d + 1) - 1) := by
  obtain ⟨m, rfl⟩ := div
  let S := (univ : Finset (Finset (Fin (d + 1)))).erase ∅
  have inj : Function.Injective (block (α := Fin (d + 1)) m) := by
    intro A B e
    by_contra h
    have t := block_size m (symmDiff_eq_empty.not.mpr h)
    rw [add_block, e, symmDiff_eq_empty.mpr rfl, card_empty] at t
    exact hk.ne t
  refine ⟨_, inferInstance, S.image (block m), ?_, ?_, ?_⟩
  · rw [card_image_of_injective S inj, card_erase_of_mem (mem_univ _)]
    simp
  · intro X hx
    obtain ⟨A, ha, rfl⟩ := mem_image.mp hx
    exact block_size m (mem_erase.mp ha).1
  · intro X hx Y hy ne
    obtain ⟨A, ha, rfl⟩ := mem_image.mp hx
    obtain ⟨B, hb, rfl⟩ := mem_image.mp hy
    have h : A ≠ B := fun e => ne (congrArg _ e)
    rw [← add_block]
    exact mem_image_of_mem _ (mem_erase.mpr ⟨symmDiff_eq_empty.not.mpr h, mem_univ _⟩)

public theorem classification (hk : 0 < k) (d : ℕ) :
    Possible k (2 ^ (d + 1) - 1) ↔ 2 ^ d ∣ k :=
  ⟨necessary hk, sufficient hk⟩

public theorem solution (k : ℕ) (hk : 0 < k) :
    (Possible k 1023 ↔ 512 ∣ k) ∧ ¬ Possible k 2023 := by
  refine ⟨classification hk 9, ?_⟩
  intro h
  obtain ⟨β, inst, G, g, size, _⟩ := adjoin hk h
  obtain ⟨r, hr⟩ := g.power
  rcases le_or_gt r 10 with a | a
  · have := Nat.pow_le_pow_right (by decide : 0 < 2) a
    omega
  · have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 11 ≤ r by omega)
    omega

end Bariz.Turkey.TST2023.P4
