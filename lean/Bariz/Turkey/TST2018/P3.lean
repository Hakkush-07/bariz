module

public import Mathlib.Data.List.Nodup
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.List.Rotate
import Mathlib.Data.List.TakeDrop

/-!
# Turkey Team Selection Test 2018, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1615891p10101662)

## Restatement

A retired linguist writes a word consisting of $n$ distinct letters. On
each subsequent move he chooses the largest $i$ for which reversing the
first $i$ letters of the last word gives a word not yet written, and writes
that word. Prove that he can make $n!$ moves, counting the initial word.

## Solution

We prove a little more. For $n\ge2$ the words can be grouped into pairs,
each consisting of a word and its reverse. This is clear for $n=2$.

Suppose we have the required list on $n$ letters, and append a new letter
$z$ to the initial word. For each pair $w,\overline w$ in the old list
write the following block of $2(n+1)$ words. Start with $wz$ and its
reverse. Then write the left cyclic shift of $wz$ and its reverse, and
continue until all $n+1$ shifts have been used.

All these words are distinct. Indeed, rotating any word until $z$ comes
last recovers either $wz$ or $\overline w z$. Within each of these two
classes the positions of $z$ are all different. The same argument shows
that different blocks are disjoint.

Inside a block we alternately reverse $n+1$ letters and $n$ letters, since
reversing the whole word and then its first $n$ letters gives a left shift.
These moves are greedy, as a second full reversal would repeat a word.
The last pair in the block is $zw,\overline w z$.

Now a full reversal would repeat $zw$. Any shorter reversal leaves $z$
last, and among the words with $z$ last we have written precisely the old
list up to $\overline w$, with $z$ appended. Hence the largest allowable
reversal is exactly the one used to start the next old pair. This proves
that the new list follows the rule. Its length is $(n+1)n!=(n+1)!$,
completing the induction. For $n=1$ the assertion is immediate. $\square$

## Formalization

The predicate $\mathrm{CanWrite}$ counts words starting with the current
word. Its set argument contains all words written before that word.
-/

namespace Bariz.Turkey.TST2018.P3

variable {α : Type*}

public def flip (i : ℕ) (w : List α) := (w.take i).reverse ++ w.drop i

public inductive CanWrite (n : ℕ) : Set (List α) → List α → ℕ → Prop
  | one {S w} (new : w ∉ S) : CanWrite n S w 1
  | more {S w i k} (new : w ∉ S) (lo : 0 < i) (hi : i ≤ n)
      (best : ∀ j, i < j → j ≤ n → flip j w ∈ insert w S)
      (tail : CanWrite n (insert w S) (flip i w) k) : CanWrite n S w (k + 1)

private def seen (S : Set (List α)) (w : List α) := insert w.reverse (insert w S)

private def Fresh (S : Set (List α)) (w : List α) : Prop :=
  w ∉ S ∧ w.reverse ∉ insert w S

-- Each pair uses a full reversal. The move to the next pair is the best shorter flip.
private inductive Pairs (n : ℕ) : Set (List α) → List α → ℕ → Prop
  | last {S w} (fresh : Fresh S w) : Pairs n S w 2
  | next {S w i k} (fresh : Fresh S w) (lo : 0 < i) (hi : i < n)
      (best : ∀ j, i < j → j < n → flip j w.reverse ∈ seen S w)
      (tail : Pairs n (seen S w) (flip i w.reverse) k) : Pairs n S w (k + 2)

variable {n k : ℕ} {S : Set (List α)} {w u : List α} {z : α}

private lemma flip_perm (i : ℕ) (w : List α) : (flip i w).Perm w := by
  simpa only [flip, List.take_append_drop] using (w.take i).reverse_perm.append_right (w.drop i)

private lemma flip_all (len : w.length = n) : flip n w = w.reverse := by
  simp [flip, ← len]

private lemma flip_append {i : ℕ} (hi : i ≤ w.length) :
    flip i (w ++ [z]) = flip i w ++ [z] := by
  simp only [flip, List.take_append_of_le_length hi, List.drop_append_of_le_length hi,
    List.append_assoc]

private lemma Pairs.valid (pairs : Pairs n S w k) (len : w.length = n) (pos : 0 < n) :
    CanWrite n S w k := by
  induction pairs with
  | last fresh =>
    refine .more fresh.1 pos le_rfl (by intros; omega) ?_
    rw [flip_all len]
    exact .one fresh.2
  | @next S w i k fresh lo hi best _ ih =>
    refine .more fresh.1 pos le_rfl (by intros; omega) ?_
    rw [flip_all len]
    refine .more fresh.2 lo hi.le ?_ (ih ((flip_perm _ _).length_eq.trans
      (List.length_reverse.trans len)))
    intro j lt le
    rcases le.eq_or_lt with rfl | h
    · rw [flip_all (List.length_reverse.trans len), List.reverse_reverse]
      exact Or.inr (Or.inl rfl)
    · exact best j lt h

-- Use the position of the new final letter to distinguish shifts.
private def row (z : α) (w : List α) (i : ℕ) := (w ++ [z]).rotate i

private lemma reverse_row {i : ℕ} (h : i ≤ w.length) :
    (row z w i).reverse = row z w.reverse (w.length - i) := by
  unfold row
  rw [List.reverse_rotate, Nat.mod_eq_of_lt (by simp; omega : i < (w ++ [z]).length),
    List.reverse_append, List.length_append, List.length_singleton,
    show w.length + 1 - i = w.length - i + 1 by omega]
  simp

private lemma shift {i : ℕ} (len : w.length = n) :
    flip n (row z w i).reverse = row z w (i + 1) := by
  have e : (row z w i).length = n + 1 := by simp [row, len]
  unfold flip
  have hs (l : List α) : (l.take 1).reverse = l.take 1 := by cases l <;> simp
  rw [List.take_reverse, List.drop_reverse, List.reverse_reverse, e,
    Nat.add_sub_cancel_left, hs, ← List.rotate_eq_drop_append_take
      (show 1 ≤ (row z w i).length by omega)]
  exact List.rotate_rotate ..

private lemma align_end (hw : (w ++ [z]).Nodup) (i : ℕ)
    (e : row z w i = u ++ [z]) : w = u := by
  have len : w.length = u.length := by simpa [row] using congrArg List.length e
  have eq : (z :: w).rotate i = z :: u := by
    have aux : ((w ++ [z]).rotate w.length).rotate i = (u ++ [z]).rotate u.length := by
      rw [List.rotate_rotate, Nat.add_comm, ← List.rotate_rotate,
        show (w ++ [z]).rotate i = _ from e, len]
    rw [List.rotate_append_length_eq, List.rotate_append_length_eq] at aux
    exact aux
  have nd : (z :: w).Nodup := List.nodup_append_comm.mp hw
  have h := congrArg List.head? eq
  rw [← List.rotate_mod, List.head?_rotate (Nat.mod_lt _ (by simp))] at h
  have zero : 0 = i % (z :: w).length :=
    (List.Nodup.getElem?_inj (by simp : 0 < (z :: w).length) nd).mp h.symm
  rw [← List.rotate_mod, ← zero, List.rotate_zero] at eq
  exact (List.cons.inj eq).2

private lemma align {i j : ℕ} (hw : (w ++ [z]).Nodup)
    (e : row z w i = row z u j) : w = u := by
  rw [row, row, eq_comm, List.rotate_eq_iff, List.rotate_rotate] at e
  exact align_end hw _ e.symm

private lemma unique {i j : ℕ} (hw : (w ++ [z]).Nodup) (hi : i ≤ w.length)
    (hj : j ≤ w.length) (e : row z w i = row z w j) : i = j := by
  have h := hw.rotate_congr (by simp) i j e
  rwa [Nat.mod_eq_of_lt (by simp; omega : i < (w ++ [z]).length),
    Nat.mod_eq_of_lt (by simp; omega : j < (w ++ [z]).length)] at h

-- Complete blocks contain all shifts of the words recorded in the smaller history.
private def large (z : α) (S : Set (List α)) : Set (List α) :=
  {x | ∃ u ∈ S, ∃ i, x = row z u i}

private def prior (z : α) (S : Set (List α)) (w : List α) (t : ℕ) : Set (List α) :=
  large z S ∪ {x | ∃ j < t, x = row z w j ∨ x = (row z w j).reverse}

private lemma record (z : α) (S : Set (List α)) (w : List α) (i : ℕ) :
    seen (prior z S w i) (row z w i) = prior z S w (i + 1) := by
  ext x
  constructor
  · rintro (e | e | old | ⟨j, hj, he⟩)
    · exact Or.inr ⟨i, by omega, .inr e⟩
    · exact Or.inr ⟨i, by omega, .inl e⟩
    · exact Or.inl old
    · exact Or.inr ⟨j, by omega, he⟩
  · rintro (old | ⟨j, hj, he⟩)
    · exact Or.inr (.inr (.inl old))
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | rfl
    · exact Or.inr (.inr (.inr ⟨j, h, he⟩))
    · exact he.elim (fun e => Or.inr (.inl e)) Or.inl

private lemma row_fresh (hw : (w ++ [z]).Nodup) (fresh : Fresh S w) {i : ℕ}
    (hi : i ≤ w.length) : Fresh (prior z S w i) (row z w i) := by
  have rev : (w.reverse ++ [z]).Nodup := by
    rw [List.nodup_append_comm, List.singleton_append, List.nodup_cons, List.nodup_reverse,
      List.mem_reverse]
    exact List.nodup_cons.mp (List.nodup_append_comm.mp hw)
  have different (a b : ℕ) (ha : a ≤ w.length) :
      (row z w a).reverse ≠ row z w b := by
    rw [reverse_row ha]
    intro e
    exact fresh.2 (Or.inl (align rev e))
  constructor
  · rintro (⟨u, hu, j, e⟩ | ⟨j, hj, e | e⟩)
    · exact fresh.1 (align hw e ▸ hu)
    · exact (Nat.ne_of_lt hj) (unique hw hi (by omega) e).symm
    · exact different _ _ (by omega) e.symm
  · rintro (e | ⟨u, hu, j, e⟩ | ⟨j, hj, e | e⟩)
    · exact different _ _ hi e
    · rw [reverse_row hi] at e
      exact fresh.2 (Or.inr (align rev e ▸ hu))
    · exact different _ _ hi e
    · exact (Nat.ne_of_lt hj) (unique hw hi (by omega) (List.reverse_inj.mp e)).symm

private lemma complete (z : α) (S : Set (List α)) (w : List α) :
    prior z S w (w.length + 1) = large z (seen S w) := by
  ext x
  constructor
  · rintro (⟨u, hu, j, e⟩ | ⟨j, hj, e | e⟩)
    · exact ⟨u, .inr (.inr hu), j, e⟩
    · exact ⟨w, .inr (.inl rfl), j, e⟩
    · exact ⟨w.reverse, .inl rfl, _, e.trans (reverse_row (by omega))⟩
  · rintro ⟨u, hu, i, rfl⟩
    let j := i % (u ++ [z]).length
    have hj : j ≤ u.length := by
      have := Nat.mod_lt i (show 0 < (u ++ [z]).length by simp)
      unfold j
      simp only [List.length_append, List.length_singleton] at *
      omega
    have e : row z u i = row z u j := (List.rotate_mod ..).symm
    rw [e]
    rcases hu with rfl | rfl | hu
    · rw [List.length_reverse] at hj
      refine Or.inr ⟨w.length - j, by omega, .inr ?_⟩
      rw [reverse_row (by omega), Nat.sub_sub_self hj]
    · exact Or.inr ⟨j, by omega, .inl rfl⟩
    · exact Or.inl ⟨u, hu, j, rfl⟩

-- Prepend all but the last pair of a block to a play starting at its last pair.
private lemma block (len : w.length = n) (pos : 0 < n) (hw : (w ++ [z]).Nodup)
    (fresh : Fresh S w) (last : Pairs (n + 1) (prior z S w n) (row z w n) (k + 2)) :
    Pairs (n + 1) (large z S) (w ++ [z]) (k + (n + 1) * 2) := by
  have all (i : ℕ) (hi : i ≤ n) :
      Pairs (n + 1) (prior z S w i) (row z w i) (k + (n + 1 - i) * 2) := by
    induction hi using Nat.decreasingInduction with
    | self => simpa using last
    | of_succ i hi ih =>
      rw [show k + (n + 1 - i) * 2 = k + (n + 1 - (i + 1)) * 2 + 2 by omega]
      refine .next (row_fresh hw fresh (by omega)) pos (by omega) (by intros; omega) ?_
      rw [record, shift len]
      exact ih
  simpa [prior, row] using all 0 (Nat.zero_le _)

private lemma expand (pairs : Pairs n S w k) (len : w.length = n)
    (pos : 0 < n) (hw : (w ++ [z]).Nodup) :
    Pairs (n + 1) (large z S) (w ++ [z]) ((n + 1) * k) := by
  induction pairs with
  | last fresh =>
    rw [← Nat.zero_add ((n + 1) * 2)]
    exact block len pos hw fresh (.last (row_fresh hw fresh len.ge))
  | @next S w i k fresh lo hi best _ ih =>
    rw [Nat.mul_add]
    apply block len pos hw fresh
    refine .next (row_fresh hw fresh len.ge) lo (by omega) ?_ ?_
    · intro j hj h
      rw [record, ← len, complete, reverse_row le_rfl, Nat.sub_self, row,
        List.rotate_zero, flip_append (by rw [List.length_reverse]; omega)]
      have old : flip j w.reverse ∈ seen S w := by
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with small | rfl
        · exact best j hj small
        rw [flip_all (List.length_reverse.trans len), List.reverse_reverse]
        exact Or.inr (.inl rfl)
      exact ⟨_, old, 0, (List.rotate_zero _).symm⟩
    · have e : (flip i w.reverse).length = n :=
        (flip_perm _ _).length_eq.trans (List.length_reverse.trans len)
      have nd : (flip i w.reverse ++ [z]).Nodup :=
        (((flip_perm i w.reverse).trans w.reverse_perm).append_right [z]).nodup_iff.mpr hw
      have fin : (row z w n).reverse = w.reverse ++ [z] := by
        rw [← len, reverse_row le_rfl, Nat.sub_self, row, List.rotate_zero]
      have full := complete z S w
      rw [len] at full
      rw [record, full, fin, flip_append (by rw [List.length_reverse]; omega)]
      exact ih e nd

private theorem pairing (w : List α) (nd : w.Nodup) (h : 2 ≤ w.length) :
    Pairs w.length ∅ w w.length.factorial := by
  induction w using List.reverseRecOn with
  | nil => simp at h
  | append_singleton w z ih =>
    by_cases many : 2 ≤ w.length
    · have small := ih (List.nodup_append.mp nd).1 many
      have step := expand small rfl (by omega) nd
      have empty : large z (∅ : Set (List α)) = ∅ := by ext; simp [large]
      rw [List.length_append, List.length_singleton, Nat.factorial_succ, ← empty]
      exact step
    · have len : (w ++ [z]).length = 2 := by
        simp only [List.length_append, List.length_singleton] at *
        omega
      rw [len, Nat.factorial_two]
      apply Pairs.last
      have single : w.length = 1 := by simpa using congrArg Nat.pred len
      obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp single
      have ne : x ≠ z := by simpa using nd
      refine ⟨by simp, ?_⟩
      rintro (e | e)
      · exact ne.symm (List.cons.inj (show [z, x] = [x, z] from e)).1
      · exact e

public theorem solution (w : List α) (nd : w.Nodup) :
    CanWrite w.length ∅ w w.length.factorial := by
  by_cases h : 2 ≤ w.length
  · exact (pairing w nd h).valid rfl (by omega)
  have e : w.length.factorial = 1 := by
    rcases (show w.length = 0 ∨ w.length = 1 by omega) with h | h <;> rw [h] <;> decide
  rw [e]
  exact .one (by simp)

end Bariz.Turkey.TST2018.P3
