module

public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Bounds.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Module.NatInt
import Mathlib.Tactic.Linarith

/-!
# Turkey Team Selection Test 2009, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h269248p1459064)

## Restatement

In a group of $2009$ people, every two distinct people have exactly one
common friend. Friendship is mutual. Find the least possible difference
between the largest and smallest numbers of friends.

## Solution

**Answer.** $2006$.

Write $N(x)$ for the friends of $x$ and $d(x)=|N(x)|$. If $x,y$ are
distinct and not friends, count the friendships between $N(x)$ and
$N(y)$. Each friend of $x$ has exactly one friend in $N(y)$, and conversely,
so $d(x)=d(y)$.

Suppose nobody knows everybody else. Each $x$ has a nonfriend $y$, and
$N(x)\cup N(y)$ has $2d(x)-1$ people and misses both $x,y$. Hence
$d(x)\le1004$. For two friends $x,y$ the union has at most $2007$ people
and contains both of them. Someone outside it is a nonfriend of both, so
$d(x)=d(y)$ in this case too.

Thus all degrees are equal to $d$. Count the two-step walks from a given
person that do not return immediately. We have $d(d-1)=2008$ since
there is one such walk to each other person. But $45\cdot44<2008<46\cdot45$.

Hence some person knows all $2008$ others. Each of those has exactly two
friends, this person and the unique friend they have in common. Conversely,
pair up $2008$ people, let the members of each pair be friends and let the
last person know everyone. This works and gives $2008-2=2006$. $\square$
-/

namespace Bariz.Turkey.TST2009.P3

open Finset

/-- One person and 1004 pairs make up our set of 2009 labels. -/
public abbrev Person := Option (Fin 1004 × Bool)

private lemma population : (univ : Finset Person).card = 2009 := by simp [Person]

variable {V : Type} [DecidableEq V]

public structure Club (F : V → Finset V) : Prop where
  irr : ∀ x, x ∉ F x
  symm : ∀ x y, x ∈ F y ↔ y ∈ F x
  unique : ∀ x y, x ≠ y → (F x ∩ F y).card = 1

variable {F : V → Finset V}

private lemma between (h : Club F) (x y : V) (no : y ∉ F x) :
    ∑ z ∈ F x, ∑ w ∈ F y, (if w ∈ F z then 1 else 0) = (F x).card := by
  calc
    _ = ∑ _z ∈ F x, 1 := by
      refine sum_congr rfl fun z hz => ?_
      rw [← sum_filter, filter_mem_eq_inter, sum_const, smul_eq_mul, mul_one,
        h.unique y z (fun eq => no (eq ▸ hz))]
    _ = _ := by simp

private lemma equal (h : Club F) {x y : V} (no : y ∉ F x) :
    (F x).card = (F y).card := by
  rw [← between h x y no, ← between h y x (mt (h.symm x y).mp no), sum_comm]
  refine sum_congr rfl fun z _ => sum_congr rfl fun w _ => ?_
  simp only [h.symm z w]

variable [Fintype V] (pop : (univ : Finset V).card = 2009) (o : V)

include pop o in
private lemma no_regular (h : Club F) (d : ℕ) (reg : ∀ x, (F x).card = d) : False := by
  let S := (univ : Finset V).erase o
  have count (y) (hy : y ∈ S) :
      ∑ z ∈ F o, (if y ∈ F z then 1 else 0) = 1 := by
    simp_rw [h.symm y]
    rw [← sum_filter, filter_mem_eq_inter, sum_const, smul_eq_mul, mul_one,
      h.unique _ _ (mem_erase.mp hy).1.symm]
  have size (z) (hz : z ∈ F o) :
      ∑ y ∈ S, (if y ∈ F z then 1 else 0) = d - 1 := by
    unfold S
    rw [← sum_filter, filter_mem_eq_inter, erase_inter, univ_inter,
      sum_const, smul_eq_mul, mul_one, card_erase_of_mem ((h.symm z o).mp hz), reg]
  have eq := sum_congr (s₁ := S) rfl count
  rw [sum_comm, sum_congr rfl size, sum_const, sum_const, reg,
    smul_eq_mul, smul_eq_mul, mul_one] at eq
  unfold S at eq
  rw [card_erase_of_mem (mem_univ _), pop] at eq
  rcases le_or_gt d 45 with lo | hi
  · have := Nat.mul_le_mul lo (Nat.sub_le_sub_right lo 1)
    omega
  · have t : 46 ≤ d := hi
    have := Nat.mul_le_mul t (Nat.sub_le_sub_right t 1)
    omega

include pop o in
private lemma universal (h : Club F) : ∃ x, ∀ y, y ≠ x → y ∈ F x := by
  by_contra! no
  have small (x) : (F x).card ≤ 1004 := by
    obtain ⟨y, ne, hy⟩ := no x
    have sub : F x ∪ F y ⊆ univ.erase x := by
      intro z hz
      refine mem_erase.mpr ⟨?_, mem_univ _⟩
      rintro rfl
      exact (mem_union.mp hz).elim (h.irr _) (fun hx => hy ((h.symm _ _).mp hx))
    have le := card_le_card sub
    rw [card_erase_of_mem (mem_univ _), pop] at le
    have sum := card_union_add_card_inter (F x) (F y)
    rw [h.unique x y ne.symm, equal h hy] at sum
    have := equal h hy
    omega
  apply no_regular pop o h (F o).card
  intro x
  by_cases adj : o ∈ F x
  · have ne : x ≠ o := fun e => h.irr _ (e ▸ adj)
    have sum := card_union_add_card_inter (F x) (F o)
    rw [h.unique _ _ ne] at sum
    have lt : (F x ∪ F o).card < (univ : Finset V).card := by
      rw [pop]
      have := small x
      have := small o
      omega
    obtain ⟨y, _, hy⟩ := exists_mem_notMem_of_card_lt_card lt
    exact (equal h (y := y) (fun hx => hy (mem_union.mpr (.inl hx)))).trans
      (equal h (y := y) (fun hn => hy (mem_union.mpr (.inr hn)))).symm
  · exact equal h adj

include pop o in
private lemma degrees (h : Club F) :
    ∃ x, (F x).card = 2008 ∧ ∀ y, y ≠ x → (F y).card = 2 := by
  obtain ⟨x, all⟩ := universal pop o h
  have eq : F x = univ.erase x := by
    ext y
    rw [mem_erase, and_iff_left (mem_univ y)]
    exact ⟨fun hy e => h.irr _ (e ▸ hy), all y⟩
  refine ⟨x, by rw [eq, card_erase_of_mem (mem_univ _), pop], ?_⟩
  intro y ne
  have hx := (h.symm _ _).mp (all y ne)
  have count := h.unique x y ne.symm
  rw [eq, erase_inter, univ_inter, card_erase_of_mem hx] at count
  omega

private def pairs : Person → Finset Person
  | none => univ.erase none
  | some (i, b) => {none, some (i, !b)}

private lemma exampleClub : Club pairs := by
  constructor
  · rintro (_ | ⟨i, b⟩) <;> simp [pairs]
  · rintro (_ | ⟨i, b⟩) (_ | ⟨j, c⟩) <;> simp [pairs]
    cases b <;> cases c <;> simp [eq_comm]
  · rintro (_ | ⟨i, b⟩) (_ | ⟨j, c⟩) ne
    · exact (ne rfl).elim
    · simp [pairs]
    · rw [inter_comm]
      simp [pairs]
    · have eq : pairs (some (i, b)) ∩ pairs (some (j, c)) = {none} := by
        ext z
        simp only [pairs, mem_inter, mem_insert, mem_singleton]
        cases b <;> cases c <;> grind
      rw [eq, card_singleton]

@[expose] public def Possible (k : ℕ) : Prop :=
  ∃ F : Person → Finset Person, Club F ∧ ∀ x y, (F x).card ≤ (F y).card + k

public theorem solution : IsLeast {k | Possible k} 2006 := by
  constructor
  · refine ⟨pairs, exampleClub, ?_⟩
    obtain ⟨x, dx, rest⟩ := degrees population none exampleClub
    intro a b
    by_cases ha : a = x <;> by_cases hb : b = x <;>
      simp_all
  · rintro k ⟨F, h, le⟩
    obtain ⟨x, dx, rest⟩ := degrees population none h
    obtain ⟨y, _, ne⟩ := exists_mem_ne (s := univ) (by rw [population]; decide) x
    have := le x y
    rw [dx, rest y ne] at this
    omega

end Bariz.Turkey.TST2009.P3
