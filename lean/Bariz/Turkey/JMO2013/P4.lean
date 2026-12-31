module

public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Order.Bounds.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Fin

/-!
# Turkey Junior Mathematical Olympiad 2013, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h564841p3302643)

## Restatement

Alice arranges an odd number of boxes in a circle and distributes $2013$ balls
among them. Bob takes all the balls in one box of his choice. Alice then chooses
half of the remaining boxes, no two adjacent in the original circle, and takes
all the balls in them. How many balls can Alice guarantee herself?

## Solution

**Answer.** $1342$.

Place $671$ balls in each of boxes $1,4,7$ on a circle of nine boxes.
Alice can choose one of
$$
\{1,4,6,8\},\quad \{4,7,9,2\},\quad \{7,1,3,5\}.
$$
Each choice collects $1342$ balls, and no box belongs to all three.

Suppose there are $2m+1$ boxes. Any choice of $m$ nonadjacent boxes leaves
just one pair of consecutive unchosen boxes. So if we list the boxes by
going two steps at a time around the circle, each possible choice consists
of $m$ consecutive terms of this new cyclic list.

Assume Alice can guarantee more than $1342$ balls. Fix one such choice $S$.
Read it in the new order and let $t$ be the first box where the running total
exceeds $671$. Both the part up to and including $t$ and the part from $t$
onwards contain at least $672$ balls.

Now let Bob take box $t$. Any new choice intersects $S$ in an interval of $S$,
since two intervals of length $m$ cannot wrap around a circle of length $2m+1$
together. So Alice misses one of these two parts entirely. She gets at most
$2013-672$ balls, a contradiction. $\square$

## Formalization

We number the boxes in the new order. A step of $m+1$ in this numbering
is a single step in the original order. The proof works for $3k$ balls.
-/

namespace Bariz.Turkey.JMO2013.P4

open Finset
open scoped Fin.NatCast

variable {m : ℕ}

@[expose] public def Legal (S : Finset (Fin (2 * m + 1))) : Prop :=
  S.card = m ∧ ∀ x ∈ S, x + ↑(m + 1) ∉ S

@[expose] public def CanTake (balls score : ℕ) : Prop :=
  ∃ (m : ℕ) (w : Fin (2 * m + 1) → ℕ), (∑ x, w x) = balls ∧
    ∀ b, ∃ S, Legal (m := m) S ∧ b ∉ S ∧ score ≤ ∑ x ∈ S, w x

private lemma short {i j : ℕ} (hi : i ≤ 2 * m) (hj : j ≤ 2 * m)
    (h : (↑i : Fin (2 * m + 1)) = ↑j) : i = j := by
  simpa only [Fin.val_natCast, Nat.mod_eq_of_lt (show i < 2 * m + 1 by omega),
    Nat.mod_eq_of_lt (show j < 2 * m + 1 by omega)] using congrArg Fin.val h

private lemma inj (a : Fin (2 * m + 1)) :
    Set.InjOn (fun i : ℕ => a + ↑i) ↑(range m) := by
  intro i hi j hj e
  simp only [mem_coe, mem_range] at hi hj
  exact short (by omega) (by omega) (add_left_cancel e)

private lemma propagate {S : Finset (Fin (2 * m + 1))} (h : Legal (m := m) S)
    (g d : Fin (2 * m + 1)) (hd : d = ↑(m + 1))
    (gap : ∀ x, x ∉ S ∧ x + d ∉ S ↔ x = g) :
    ∀ i : ℕ, i < m → g + 1 + ↑i ∈ S := by
  have step : d + d = 1 := by
    rw [hd, ← Nat.cast_add, show m + 1 + (m + 1) = 2 * m + 1 + 1 by omega,
      Nat.cast_add, Fin.natCast_self, zero_add, Nat.cast_one]
  have force (x : Fin (2 * m + 1)) (hn : x + d ∉ S) (hne : x + d ≠ g) : x + 1 ∈ S := by
    by_contra hm
    exact hne ((gap (x + d)).mp ⟨hn, by rw [add_assoc, step]; exact hm⟩)
  have ne (i : ℕ) (hi : i < m) : g + ↑i + d ≠ g := by
    intro e
    have eq : (↑(i + (m + 1)) : Fin (2 * m + 1)) = ↑(0 : ℕ) := by
      rw [Nat.cast_add, ← hd, Nat.cast_zero]
      exact add_left_cancel ((add_assoc _ _ _).symm.trans (e.trans (add_zero g).symm))
    have := short (by omega) (by omega) eq
    omega
  intro i hi
  induction i with
  | zero =>
    rw [add_right_comm]
    apply force _ _ (ne 0 hi)
    rw [Nat.cast_zero, add_zero]
    exact ((gap g).mpr rfl).2
  | succ j ih =>
    have hn := ne (j + 1) hi
    rw [Nat.cast_add, Nat.cast_one, add_comm (↑j : Fin (2 * m + 1)), ← add_assoc] at hn
    rw [Nat.cast_succ, ← add_assoc]
    apply force _ _ hn
    rw [hd]
    exact h.2 _ (ih (by omega))

/-- Starting just after the unique double gap forces the entire choice. -/
private lemma interval {S : Finset (Fin (2 * m + 1))} (h : Legal (m := m) S) :
    ∃ a : Fin (2 * m + 1), S = (range m).image (fun i => a + ↑i) := by
  let d : Fin (2 * m + 1) := ↑(m + 1)
  let U := S.image (· - d)
  have miss : Disjoint S U := by
    apply disjoint_left.mpr
    intro x hx hu
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hu
    exact h.2 _ hx (by simpa [d] using hy)
  have one : (univ \ (S ∪ U)).card = 1 := by
    rw [card_sdiff_of_subset (subset_univ _), card_union_of_disjoint miss,
      show U.card = S.card from card_image_of_injOn (fun _ _ _ _ e => sub_left_inj.mp e), h.1]
    simp [two_mul]
  obtain ⟨g, hg⟩ := card_eq_one.mp one
  have gap (x : Fin (2 * m + 1)) : x ∉ S ∧ x + d ∉ S ↔ x = g := by
    have e : x ∈ U ↔ x + d ∈ S := by simp [U, sub_eq_iff_eq_add]
    rw [← mem_singleton, ← hg]
    simp [e]
  have forced := propagate h g d rfl gap
  refine ⟨g + 1, Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
  · exact image_subset_iff.mpr fun i hi => forced i (mem_range.mp hi)
  · rw [card_image_of_injOn (inj _), card_range, h.1]

/-- No other legal choice can leave and re-enter this interval. -/
private lemma between {S : Finset (Fin (2 * m + 1))} (h : Legal (m := m) S)
    (a : Fin (2 * m + 1)) {i j t : ℕ} (hi : i ≤ t) (hj : t ≤ j) (hm : j < m)
    (left : a + ↑i ∈ S) (right : a + ↑j ∈ S) : a + ↑t ∈ S := by
  obtain ⟨b, rfl⟩ := interval h
  obtain ⟨u, hu, eu⟩ := mem_image.mp left
  obtain ⟨v, hv, ev⟩ := mem_image.mp right
  rw [mem_range] at hu hv
  have eq : u + j = v + i := by
    apply short (m := m) (by omega) (by omega)
    apply add_left_cancel (a := b)
    rw [Nat.cast_add, Nat.cast_add, ← add_assoc, ← add_assoc, eu, ev, add_right_comm]
  refine mem_image.mpr ⟨u + (t - i), mem_range.mpr (by omega), ?_⟩
  rw [Nat.cast_add, ← add_assoc, eu, add_assoc, ← Nat.cast_add, Nat.add_sub_of_le hi]

private lemma median (w : ℕ → ℕ) {k : ℕ} (h : 2 * k < ∑ i ∈ range m, w i) :
    ∃ t < m, k < ∑ i ∈ range (t + 1), w i ∧ k < ∑ i ∈ range m \ range t, w i := by
  have ex : ∃ n, k < ∑ i ∈ range n, w i := ⟨m, by omega⟩
  have hm := Nat.find_min' ex (m := m) (by omega)
  have ht := Nat.find_spec ex
  have hl : ∀ t < Nat.find ex, ¬ k < ∑ i ∈ range t, w i := fun _ => Nat.find_min ex
  generalize Nat.find ex = r at hm ht hl
  cases r with
  | zero => simp at ht
  | succ t =>
    refine ⟨t, by omega, ht, ?_⟩
    have := sum_sdiff (range_mono (show t ≤ m by omega)) (f := w)
    have := hl t (by omega)
    omega

private lemma upper {k r : ℕ} (h : CanTake (3 * k) r) : r ≤ 2 * k := by
  by_contra! hr
  obtain ⟨m, w, tot, reply⟩ := h
  obtain ⟨S, hs, _, big⟩ := reply 0
  obtain ⟨a, rfl⟩ := interval hs
  rw [sum_image (inj a)] at big
  let f (i : ℕ) := a + ↑i
  obtain ⟨t, ht, left, right⟩ := median (fun i => w (f i)) (hr.trans_le big)
  obtain ⟨T, hT, avoid, amt⟩ := reply (f t)
  have meet (I : Finset ℕ) (sub : I ⊆ range m) (many : k < ∑ i ∈ I, w (f i)) :
      ∃ i ∈ I, f i ∈ T := by
    by_contra! none
    have small : I.image f ⊆ univ \ T := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      exact mem_sdiff.mpr ⟨mem_univ _, none i hi⟩
    have bound := sum_le_sum_of_subset (f := w) small
    rw [sum_image ((inj a).mono sub)] at bound
    unfold f at many
    have := sum_sdiff (subset_univ T) (f := w)
    omega
  obtain ⟨i, hi, inT⟩ := meet _ (range_mono ht) left
  obtain ⟨j, hj, jnT⟩ := meet _ sdiff_subset right
  simp only [mem_sdiff, mem_range] at hi hj
  exact avoid (between hT a (i := i) (j := j) (by omega) (by omega) hj.1 inT jnT)

private lemma nine (k : ℕ) : CanTake (3 * k) (2 * k) := by
  let w (i : Fin 9) := if i = 0 ∨ i = 3 ∨ i = 6 then k else 0
  let A : Finset (Fin 9) := {0, 6, 7, 8}
  let B : Finset (Fin 9) := {3, 4, 5, 6}
  let C : Finset (Fin 9) := {0, 1, 2, 3}
  refine ⟨4, w, ?_, fun b => ?_⟩
  · simp [Fin.sum_univ_succ, w]
    omega
  have miss : b ∉ A ∨ b ∉ B ∨ b ∉ C := by
    revert b
    decide +kernel
  rcases miss with ha | hb | hc
  · refine ⟨A, ?_, ha, ?_⟩
    · unfold Legal
      decide +kernel
    · simp [A, w]
      omega
  · refine ⟨B, ?_, hb, ?_⟩
    · unfold Legal
      decide +kernel
    · simp [B, w]
      omega
  · refine ⟨C, ?_, hc, ?_⟩
    · unfold Legal
      decide +kernel
    · simp [C, w]
      omega

public theorem triples (k : ℕ) : IsGreatest {r | CanTake (3 * k) r} (2 * k) :=
  ⟨nine k, fun _ h => upper h⟩

public theorem solution : IsGreatest {r | CanTake 2013 r} 1342 := triples 671

end Bariz.Turkey.JMO2013.P4
