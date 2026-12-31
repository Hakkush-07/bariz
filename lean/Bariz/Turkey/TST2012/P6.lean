module

public import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Group.Nat.Defs

/-!
# Turkey Team Selection Test 2012, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h471788p2641353)

## Restatement

Alice and Bob have $2012$ pieces numbered $1,\ldots,2012$ and a row of $m$
empty squares. On each turn Alice chooses an unused piece and Bob places it
in an empty square. Bob wins if after $k$ turns the pieces on the board are
in increasing order from left to right. For which positive integers $m,k$,
with $k\le\min(m,2012)$, can Bob guarantee a win?

## Solution

**Answer.** $m\ge\min(2012,2^k-1)$.

For $m\ge2012$, Bob puts each piece in the square of the same number.
For $m\ge2^k-1$, he uses the middle square of a block of $2^k-1$ squares.
This leaves $2^{k-1}-1$ squares on each side. He repeats this rule on the
appropriate side for each new piece. Even if all remaining pieces go to
the same side, there is room.

Conversely, suppose a gap contains $s$ available numbers and there are
$t$ turns left. We show that Bob needs at least $\min(s,2^t-1)$ empty
squares in this gap. This is clear for $s=0$ or $t=0$. Otherwise Alice
chooses the $\min(s,2^{t-1})$-th smallest available number in the gap.
She can play on either side next, so Bob must leave enough room for both
possibilities. If $s\le2^{t-1}$, all $s-1$ smaller numbers need room.
Otherwise the two sides require at least $2^{t-1}-1$ and
$\min(s-2^{t-1},2^{t-1}-1)$ squares by induction. Including the new
piece gives the claim, which we apply to the entire board. $\square$

## Formalization

A pair records a piece number and its square. We include fixed pairs
$(0,0)$ and $(n+1,m+1)$ just beyond the ends. An inversion can never be
repaired, so Bob must preserve order at every turn.
-/

namespace Bariz.Turkey.TST2012.P6

open Finset

public abbrev Board := Finset (ℕ × ℕ)

@[expose] public def Ordered (S : Board) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, p.1 < q.1 → p.2 < q.2

@[expose] public def Wins (n m : ℕ) : ℕ → Board → Prop
  | 0, S => Ordered S
  | k + 1, S => Ordered S ∧ ∀ i, 1 ≤ i → i ≤ n → (∀ p ∈ S, p.1 ≠ i) →
      ∃ j, 1 ≤ j ∧ j ≤ m ∧ (∀ p ∈ S, p.2 ≠ j) ∧
        Wins n m k (insert (i, j) S)

private def Spaced (k : ℕ) (S : Board) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, p.1 < q.1 → p.2 + min (q.1 - p.1) (2 ^ k) ≤ q.2

variable {k n m : ℕ} {S : Board}

private lemma Spaced.ordered (h : Spaced k S) : Ordered S := by
  intro p hp q hq lt
  have := h p hp q hq lt
  have := Nat.two_pow_pos k
  omega

/-- The largest lower bound from a smaller piece meets every upper bound. -/
private lemma enough (left : (0, 0) ∈ S) (right : (n + 1, m + 1) ∈ S)
    (h : Spaced k S) : Wins n m k S := by
  induction k generalizing S with
  | zero => exact h.ordered
  | succ k ih =>
    refine ⟨h.ordered, ?_⟩
    intro i hi hn unused
    let L := S.filter fun p => p.1 < i
    let need := fun p : ℕ × ℕ => p.2 + min (i - p.1) (2 ^ k)
    obtain ⟨u, hu, mx⟩ := exists_max_image L need ⟨(0, 0), mem_filter.mpr ⟨left, hi⟩⟩
    obtain ⟨us, ui⟩ := mem_filter.mp hu
    let j := need u
    have space : Spaced k (insert (i, j) S) := by
      intro p hp q hq pq
      rcases mem_insert.mp hp with rfl | hp <;> rcases mem_insert.mp hq with rfl | hq
      · exact (lt_irrefl _ pq).elim
      · change i < q.1 at pq
        have hh := h u us q hq (lt_trans ui pq)
        rw [pow_succ] at hh
        change need u + min (q.1 - i) (2 ^ k) ≤ q.2
        unfold need
        omega
      · exact mx p (mem_filter.mpr ⟨hp, pq⟩)
      · have hh := h p hp q hq pq
        rw [pow_succ] at hh
        omega
    have ord := space.ordered
    have here := mem_insert_self (i, j) S
    have lo : (0, 0) ∈ insert (i, j) S := mem_insert_of_mem left
    have up : (n + 1, m + 1) ∈ insert (i, j) S := mem_insert_of_mem right
    refine ⟨j, ord _ lo _ here hi, Nat.le_of_lt_succ (ord _ here _ up (Nat.lt_succ_of_le hn)),
      ?_, ih lo up space⟩
    intro p hp
    rcases lt_or_gt_of_ne (unused p hp) with lt | gt
    · exact (ord p (mem_insert_of_mem hp) _ here lt).ne
    · exact (ord _ here p (mem_insert_of_mem hp) gt).ne'

/-- Alice can concentrate the remaining turns in either new gap. -/
private lemma necessary (win : Wins n m k S) (p q : ℕ × ℕ)
    (hp : p ∈ S) (hq : q ∈ S) (lt : p.1 < q.1) (top : q.1 ≤ n + 1)
    (gap : ∀ r ∈ S, r.1 ≤ p.1 ∨ q.1 ≤ r.1) :
    p.2 + min (q.1 - p.1) (2 ^ k) ≤ q.2 := by
  induction k generalizing S p q with
  | zero =>
    have h := (show Ordered S from win) p hp q hq lt
    rw [pow_zero]
    omega
  | succ k ih =>
    by_cases adj : q.1 = p.1 + 1
    · have h : Ordered S := (show Ordered S ∧ _ from win).1
      have := h p hp q hq lt
      omega
    let i := p.1 + min (q.1 - p.1 - 1) (2 ^ k)
    have pos := Nat.two_pow_pos k
    have pi : p.1 < i := by unfold i; omega
    have iq : i < q.1 := by unfold i; omega
    rw [Wins] at win
    obtain ⟨j, _, _, _, w⟩ := win.2 i (by omega) (by omega)
      (fun r hr => by have := gap r hr; omega)
    have hi := mem_insert_self (i, j) S
    have a := ih w p (i, j) (mem_insert_of_mem hp) hi pi (by dsimp; omega) (by
      intro r hr
      rcases mem_insert.mp hr with rfl | hr
      · exact .inr le_rfl
      · exact (gap r hr).imp_right (le_trans iq.le))
    have b := ih w (i, j) q hi (mem_insert_of_mem hq) iq top (by
      intro r hr
      rcases mem_insert.mp hr with rfl | hr
      · exact .inl le_rfl
      · exact (gap r hr).imp_left (fun h => le_trans h pi.le))
    dsimp only [i] at a b
    rw [pow_succ]
    omega

public theorem criterion (n m k : ℕ) :
    Wins n m k {(0, 0), (n + 1, m + 1)} ↔ min n (2 ^ k - 1) ≤ m := by
  have pos := Nat.two_pow_pos k
  constructor
  · intro h
    have := necessary h (0, 0) (n + 1, m + 1) (by simp) (by simp)
      (Nat.zero_lt_succ n) le_rfl (by simp)
    dsimp at this
    omega
  · intro h
    apply enough (by simp) (by simp)
    intro p hp q hq pq
    simp only [mem_insert, mem_singleton] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> dsimp at pq ⊢ <;> omega

public theorem solution (m k : ℕ) :
    Wins 2012 m k {(0, 0), (2013, m + 1)} ↔ min 2012 (2 ^ k - 1) ≤ m :=
  criterion 2012 m k

end Bariz.Turkey.TST2012.P6
