module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Fin

/-!
# Turkey Junior Mathematical Olympiad 2022, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2983559p26754313)

## Restatement

In a school of $101$ students, each student has at least one friend among
the other students. Show that for each integer $1<n<101$, we can select
$n$ students so that each has a friend among the other selected students.

## Solution

Call a group good if every member has a friend in the group. We can always
enlarge a good group by two, as long as two or more students are left.
Indeed, if two of the remaining students are friends, add them. Otherwise
every remaining student has a friend in the group, so we can add any two.

Starting with the empty group, we thus get all even sizes. In particular,
take a good group of $100$. The remaining student has a friend in this
group, who in turn has a friend in the group. These three students form
a good group of size $3$. Enlarging it by two at a time gives all the odd
sizes we need. The same proof works for any odd school size. $\square$
-/

namespace Bariz.Turkey.JMO2022.P2

open Finset

variable {m : ℕ} {R : Fin m → Fin m → Prop} {s : Finset (Fin m)}

@[expose] public def Good (R : Fin m → Fin m → Prop) (s : Finset (Fin m)) : Prop :=
  ∀ x ∈ s, ∃ y ∈ s, x ≠ y ∧ R x y

private lemma outside (h : s.card < m) : ∃ x, x ∉ s := by
  have lt : s.card < (univ : Finset (Fin m)).card := by simpa using h
  obtain ⟨x, _, hx⟩ := exists_mem_notMem_of_card_lt_card lt
  exact ⟨x, hx⟩

private lemma add_one (hs : Good R s) {x y : Fin m} (hy : y ∈ s) (ne : x ≠ y) (h : R x y) :
    Good R (insert x s) := by
  intro z hz
  rcases mem_insert.mp hz with rfl | hz
  · exact ⟨y, mem_insert_of_mem hy, ne, h⟩
  obtain ⟨w, hw, hw'⟩ := hs z hz
  exact ⟨w, mem_insert_of_mem hw, hw'⟩

private lemma add_pair (hs : Good R s) (sym : ∀ x y, R x y → R y x)
    {x y : Fin m} (ne : x ≠ y) (h : R x y) : Good R (insert x (insert y s)) := by
  intro z hz
  rcases mem_insert.mp hz with rfl | hz
  · exact ⟨y, by simp, ne, h⟩
  rcases mem_insert.mp hz with rfl | hz
  · exact ⟨x, by simp, ne.symm, sym _ _ h⟩
  obtain ⟨w, hw, hw'⟩ := hs z hz
  exact ⟨w, mem_insert_of_mem (mem_insert_of_mem hw), hw'⟩

private lemma enlarge (sym : ∀ x y, R x y → R y x) (all : ∀ x, ∃ y, x ≠ y ∧ R x y)
    (hs : Good R s) (room : s.card + 2 ≤ m) :
    ∃ t, t.card = s.card + 2 ∧ Good R t := by
  by_cases pair : ∃ x ∉ s, ∃ y ∉ s, x ≠ y ∧ R x y
  · obtain ⟨x, hx, y, hy, ne, h⟩ := pair
    exact ⟨insert x (insert y s), by simp [hx, hy, ne], add_pair hs sym ne h⟩
  have inside (x : Fin m) (hx : x ∉ s) : ∃ y ∈ s, x ≠ y ∧ R x y := by
    obtain ⟨y, ne, h⟩ := all x
    exact ⟨y, by_contra fun hy => pair ⟨x, hx, y, hy, ne, h⟩, ne, h⟩
  obtain ⟨x, hx⟩ := outside (s := s) (by omega)
  obtain ⟨y, hy⟩ := outside (s := insert x s) (by rw [card_insert_of_notMem hx]; omega)
  obtain ⟨u, hu, xu, hxu⟩ := inside x hx
  obtain ⟨v, hv, yv, hyv⟩ := inside y (fun h => hy (mem_insert_of_mem h))
  refine ⟨insert y (insert x s), ?_, add_one (add_one hs hu xu hxu) (mem_insert_of_mem hv) yv hyv⟩
  rw [card_insert_of_notMem hy, card_insert_of_notMem hx]

private lemma build (sym : ∀ x y, R x y → R y x) (all : ∀ x, ∃ y, x ≠ y ∧ R x y)
    (hs : Good R s) (k : ℕ) (room : s.card + 2 * k ≤ m) :
    ∃ t, t.card = s.card + 2 * k ∧ Good R t := by
  induction k with
  | zero => exact ⟨s, by simp, hs⟩
  | succ k ih =>
    obtain ⟨t, size, ht⟩ := ih (by omega)
    obtain ⟨u, size', hu⟩ := enlarge sym all ht (by omega)
    exact ⟨u, by omega, hu⟩

public theorem odd_school (odd : m % 2 = 1) (sym : ∀ x y, R x y → R y x)
    (all : ∀ x, ∃ y, x ≠ y ∧ R x y) {n : ℕ} (hn : 1 < n) (le : n ≤ m) :
    ∃ t, t.card = n ∧ Good R t := by
  have empty : Good R ∅ := by simp [Good]
  by_cases even : n % 2 = 0
  · obtain ⟨t, size, ht⟩ := build sym all empty (n / 2) (by rw [card_empty]; omega)
    exact ⟨t, by rw [card_empty] at size; omega, ht⟩
  obtain ⟨s, size, hs⟩ := build sym all empty (m / 2) (by rw [card_empty]; omega)
  rw [card_empty] at size
  obtain ⟨x, hx⟩ := outside (s := s) (by omega)
  obtain ⟨y, ne, h⟩ := all x
  have hy : y ∈ s := by
    by_contra hy
    have sub := card_le_univ (insert x (insert y s))
    simp [ne, hx, hy] at sub
    omega
  obtain ⟨z, hz, yz, h'⟩ := hs y hy
  have triple := add_one (add_pair empty sym yz h') (mem_insert_self _ _) ne h
  have xz : x ≠ z := fun e => hx (e ▸ hz)
  have three : (insert x (insert y (insert z (∅ : Finset (Fin m))))).card = 3 := by
    simp [ne, yz, xz]
  obtain ⟨t, size', ht⟩ := build sym all triple ((n - 3) / 2) (by omega)
  exact ⟨t, by omega, ht⟩

public theorem solution (R : Fin 101 → Fin 101 → Prop) (sym : ∀ x y, R x y → R y x)
    (all : ∀ x, ∃ y, x ≠ y ∧ R x y) {n : ℕ} (hn : 1 < n) (lt : n < 101) :
    ∃ t, t.card = n ∧ Good R t :=
  odd_school (by decide) sym all hn lt.le

end Bariz.Turkey.JMO2022.P2
