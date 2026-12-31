module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Turkey Team Selection Test 2016, Problem 7

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1225647p6159652)

## Restatement

Let $A_1,\ldots,A_k$ be distinct subsets of $\{1,2,\ldots,2016\}$. Suppose
that $A_i\cap A_j$ is an arithmetic progression for all $i<j$, where sets
of at most two elements, including the empty set, count as arithmetic
progressions. What is the largest possible value of $k$?

## Solution

**Answer.** $\displaystyle 1+2016+\binom{2016}2+\binom{2016}3$.

Take all subsets of size at most three. Two different such subsets have
at most two elements in common, so this family works.

For the upper bound, we mark at most three elements of each member $A$.
If $|A|\le2$, mark all its elements. Otherwise mark its two smallest
elements $a<b$, and put $d=b-a$. If some element is not of the form
$a+jd$ with $j$ a nonnegative integer, mark one such element. If there
is no such element, mark the largest element of $A$.

We claim that any arithmetic progression contained in $A$ and containing
all its marks must equal $A$. This is clear when $|A|\le2$. Otherwise the
progression begins with $a,b$ and has common difference $d$. Thus the
third mark cannot be outside the sequence $a,a+d,a+2d,\ldots$. It must
be the largest element of $A$, and the progression must contain every
term up to that element. In particular it contains all of $A$.

Now if two different members had the same marks, their intersection would
be an arithmetic progression containing those marks, hence equal to both
members. This is impossible. The sets of marks are therefore distinct,
giving the claimed bound. $\square$
-/

namespace Bariz.Turkey.TST2016.P7

open Finset

/-- Each term belongs to a common progression, along with all preceding terms. -/
@[expose] public def Progression (A : Finset ℕ) : Prop :=
  ∃ a d : ℕ, 0 < d ∧ ∀ x ∈ A, ∃ j : ℕ, x = a + j * d ∧ ∀ i ≤ j, a + i * d ∈ A

@[expose] public def Family (U : Finset ℕ) (F : Finset (Finset ℕ)) : Prop :=
  (∀ A ∈ F, A ⊆ U) ∧ ∀ A ∈ F, ∀ B ∈ F, A ≠ B → Progression (A ∩ B)

private lemma two {a b : ℕ} (h : a < b) : Progression {a, b} := by
  refine ⟨a, b - a, by omega, ?_⟩
  intro x hx
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl
  · refine ⟨0, by simp, ?_⟩
    intro i hi
    simp [show i = 0 by omega]
  · refine ⟨1, by rw [one_mul]; omega, ?_⟩
    intro i hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · simp
    · simp only [one_mul, mem_insert, mem_singleton]
      omega

private lemma tiny {A : Finset ℕ} (h : A.card ≤ 2) : Progression A := by
  rcases (show A.card = 0 ∨ A.card = 1 ∨ A.card = 2 by omega) with e | e | e
  · rw [card_eq_zero.mp e]
    exact ⟨0, 1, by decide, by simp⟩
  · obtain ⟨x, rfl⟩ := card_eq_one.mp e
    refine ⟨x, 1, by decide, ?_⟩
    simp
  · obtain ⟨a, b, ne, rfl⟩ := card_eq_two.mp e
    rcases ne.lt_or_gt with ab | ba
    · exact two ab
    · rw [pair_comm]
      exact two ba

private def smallSets (U : Finset ℕ) := U.powerset.filter fun A => A.card ≤ 3

private lemma member {U A : Finset ℕ} : A ∈ smallSets U ↔ A ⊆ U ∧ A.card ≤ 3 := by
  simp [smallSets]

private lemma example_family (U : Finset ℕ) : Family U (smallSets U) := by
  refine ⟨fun _ ha => (member.mp ha).1, ?_⟩
  intro A ha B hb ne
  apply tiny
  by_contra! large
  have a : A ∩ B = A :=
    eq_of_subset_of_card_le inter_subset_left ((member.mp ha).2.trans large)
  have b : A ∩ B = B :=
    eq_of_subset_of_card_le inter_subset_right ((member.mp hb).2.trans large)
  exact ne (a.symm.trans b)

private lemma count (U : Finset ℕ) :
    (smallSets U).card = 1 + U.card + U.card.choose 2 + U.card.choose 3 := by
  have in_range : Set.MapsTo Finset.card ↑(smallSets U) ↑(range 4) :=
    fun _ hx => mem_range.mpr (Nat.lt_succ_of_le (member.mp hx).2)
  rw [card_eq_sum_card_fiberwise in_range]
  have fiber (i : ℕ) (hi : i ∈ range 4) :
      (smallSets U).filter (fun A => A.card = i) = U.powersetCard i := by
    rw [mem_range] at hi
    ext A
    simp only [mem_filter, member, mem_powersetCard]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by omega⟩, h.2⟩⟩
  rw [sum_congr rfl (fun i hi => congrArg Finset.card (fiber i hi))]
  simp [card_powersetCard, sum_range_succ]

/-- A subprogression containing the first two elements has a forced common difference. -/
private lemma fixed_step {A B : Finset ℕ} {a b : ℕ}
    (sub : B ⊆ A) (prog : Progression B) (ha : a ∈ B) (hb : b ∈ B) (lt : a < b)
    (least : ∀ x ∈ A, a ≤ x) (next : ∀ x ∈ A, x ≠ a → b ≤ x) :
    ∀ x ∈ B, ∃ j, x = a + j * (b - a) ∧ ∀ i ≤ j, a + i * (b - a) ∈ B := by
  obtain ⟨u, d, pos, h⟩ := prog
  obtain ⟨j, e, hist⟩ := h a ha
  have hu : u ∈ B := by simpa using hist 0 (by omega)
  have start : u = a := by have := least u (sub hu); omega
  subst u
  obtain ⟨k, eq, path⟩ := h b hb
  have one : 1 ≤ k := by
    by_contra! bad
    rw [show k = 0 by omega, zero_mul] at eq
    omega
  have jump : a + d ∈ B := by simpa using path 1 one
  have bound := next _ (sub jump) (by omega)
  have kd := Nat.mul_le_mul_right d one
  rw [one_mul] at kd
  have diff : b - a = d := by omega
  rw [diff]
  exact h

private lemma marks (A : Finset ℕ) :
    ∃ M : Finset ℕ, M ⊆ A ∧ M.card ≤ 3 ∧
      ∀ B ⊆ A, M ⊆ B → Progression B → B = A := by
  by_cases small : A.card ≤ 2
  · exact ⟨A, Subset.refl _, by omega, fun _ s t _ => Subset.antisymm s t⟩
  have ne : A.Nonempty := card_pos.mp (by omega)
  let a := A.min' ne
  have ha : a ∈ A := min'_mem _ _
  have erase : (A.erase a).Nonempty := by
    rw [← card_pos, card_erase_of_mem ha]
    omega
  let b := (A.erase a).min' erase
  obtain ⟨ba, hb⟩ := mem_erase.mp (show b ∈ A.erase a from min'_mem _ _)
  have least (x : ℕ) (hx : x ∈ A) : a ≤ x := min'_le _ _ hx
  have next (x : ℕ) (hx : x ∈ A) (diff : x ≠ a) : b ≤ x :=
    min'_le _ _ (mem_erase.mpr ⟨diff, hx⟩)
  have lt := lt_of_le_of_ne (least b hb) ba.symm
  -- If possible, mark a point off the grid. Otherwise mark the largest point.
  let grid (x : ℕ) := ∃ j, x = a + j * (b - a)
  have pick : ∃ c ∈ A, grid c → ∀ x ∈ A, grid x ∧ x ≤ c := by
    by_cases all : ∀ x ∈ A, grid x
    · exact ⟨A.max' ne, max'_mem _ _, fun _ x hx => ⟨all x hx, le_max' _ _ hx⟩⟩
    push Not at all
    obtain ⟨c, hc, bad⟩ := all
    exact ⟨c, hc, fun h => (bad h).elim⟩
  obtain ⟨c, hc, pick⟩ := pick
  refine ⟨{a, b, c}, ?_, ?_, ?_⟩
  · exact insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc))
  · have := card_insert_le a {b, c}
    have := card_insert_le b {c}
    rw [card_singleton] at this
    omega
  · intro B sub contain h
    have step := fixed_step sub h (a := a) (b := b) (contain (by simp)) (contain (by simp))
      lt least next
    obtain ⟨k, eq, hist⟩ := step c (contain (by simp))
    apply Subset.antisymm sub
    intro x hx
    obtain ⟨⟨j, e⟩, le⟩ := pick ⟨k, eq⟩ x hx
    have cmp : j * (b - a) ≤ k * (b - a) := by omega
    rw [e]
    exact hist j (Nat.le_of_mul_le_mul_right cmp (by omega))

private lemma upper {U : Finset ℕ} {F : Finset (Finset ℕ)} (h : Family U F) :
    F.card ≤ (smallSets U).card := by
  choose mark sub size full using marks
  apply card_le_card_of_injOn mark
  · intro A ha
    exact member.mpr ⟨(sub A).trans (h.1 A ha), size A⟩
  · intro A ha B hb eq
    by_contra ne
    have prog := h.2 A ha B hb ne
    have inter : mark A ⊆ A ∩ B := subset_inter (sub A) (by rw [eq]; exact sub B)
    have a := full A _ inter_subset_left inter prog
    have b := full B _ inter_subset_right (eq ▸ inter) prog
    exact ne (a.symm.trans b)

public theorem maximum (U : Finset ℕ) :
    (∀ F, Family U F → F.card ≤ 1 + U.card + U.card.choose 2 + U.card.choose 3) ∧
    ∃ F, Family U F ∧ F.card = 1 + U.card + U.card.choose 2 + U.card.choose 3 :=
  ⟨fun _ h => (upper h).trans (count U).le, _, example_family U, count U⟩

public theorem solution :
    (∀ F, Family (Icc 1 2016) F →
      F.card ≤ 1 + 2016 + Nat.choose 2016 2 + Nat.choose 2016 3) ∧
    ∃ F, Family (Icc 1 2016) F ∧
      F.card = 1 + 2016 + Nat.choose 2016 2 + Nat.choose 2016 3 := by
  have size : (Icc 1 2016 : Finset ℕ).card = 2016 := by rw [Nat.card_Icc]
  simpa only [size] using maximum (Icc 1 2016)

end Bariz.Turkey.TST2016.P7
