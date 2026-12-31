module

public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.List.Range
public import Mathlib.Order.Bounds.Defs
import Mathlib.Data.List.Nodup
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

/-!
# Turkey Team Selection Test 2026, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3804591p37635680)

## Restatement

A row of $n$ balls is numbered from $1$ to $n$ in some order. If the last ball
has label $k<n$, Aslı takes the ball in position $k$, counting from the front,
and moves it to the end of the row. She repeats this until the last ball has
label $n$. What is the maximum possible number of moves?

## Solution

**Answer.** $2^{n-1}-1$.

Reverse the line and replace each label $k$ by $n-k$. Now a head label $x$
brings the ball at index $x$ to the front, counting from zero.

We bound every play on $n$ distinct labels, allowing play to stop if the
index is out of range. Some ball has a label outside $1,\ldots,n-1$.
Follow this ball. While there are $i$ balls ahead of it, all moves confined
to those $i$ balls form a smaller game. Inductively there are at most
$2^{i-1}-1$ such moves. The next move either selects the marked ball and
ends play or increases $i$ by one. Summing $2^{i-1}$ from $1$ to $n-1$
gives the bound $2^{n-1}-1$.

Write $D_i=(i,i-1,\ldots,1)$. Start with $(n-1,0,D_{n-2})$ for $n>1$.
Whenever $n-1$ is on top, the next move takes the last ball. These are
successively $1,2,\ldots,n-2,0$. After taking $i>0$, the prefix
$(i,n-1,D_{i-1})$ plays the same game with $n-1$ as its marker, taking
$2^i-1$ moves to become $(n-1,D_i)$. Thus every phase attains its bound. $\square$
-/

open List

namespace Bariz.Turkey.TST2026.P2

/-- Read from the end and replace each label k by n-k. If the head is x,
bring the ball at zero-based index x to the front. Zero stops the game.
A play may also be just part of a game. -/
public inductive Play : List ℕ → ℕ → List ℕ → Prop
  | stop (l) : Play l 0 l
  | step {x y k : ℕ} {b t l : List ℕ} (pos : x = b.length + 1)
      (rest : Play (y :: x :: (b ++ t)) k l) :
      Play (x :: (b ++ y :: t)) (k + 1) l

variable {a b c l t : List ℕ} {x y z n i j k : ℕ}

lemma perm (h : Play a k b) : a ~ b := by
  induction h with
  | stop => exact .refl _
  | @step x y k b t l _ _ ih =>
    exact (perm_middle (l₁ := x :: b) (a := y) (l₂ := t)).trans ih

lemma join (h : Play a i b) (g : Play b j c) : Play a (i + j) c := by
  induction h with
  | stop => simpa using g
  | step pos _ ih => rw [Nat.succ_add]; exact .step pos (ih g)

lemma extend (h : Play a k b) (t : List ℕ) : Play (a ++ t) k (b ++ t) := by
  induction h with
  | stop => exact .stop _
  | step pos _ ih =>
    simp only [cons_append, append_assoc] at ih ⊢
    exact .step pos ih

lemma stops (h : Play (z :: t) k l) (bad : z = 0 ∨ t.length < z) : k = 0 := by
  cases h with
  | stop => rfl
  | step pos _ => simp only [length_append, length_cons] at bad; omega

/-- A prefix of length n has only n-1 legal positive indices. -/
lemma inactive (nd : a.Nodup) (len : a.length = n) (hn : 0 < n) :
    ∃ z ∈ a, z = 0 ∨ n ≤ z := by
  by_contra! all
  have sub : a.toFinset ⊆ Finset.Ico 1 n := by
    intro z hz
    have := all z (mem_toFinset.mp hz)
    exact Finset.mem_Ico.mpr ⟨by omega, this.2⟩
  have le := Finset.card_le_card sub
  rw [toFinset_card_of_nodup nd, Nat.card_Ico] at le
  omega

/-- Follow an inactive ball z. There are i+1 balls ahead of it.
The j moves since it last shifted have all been played on that prefix.
Together with k remaining moves they cost at most 2^(n-1) - 2^i. -/
lemma phase (bad : z = 0 ∨ n ≤ z)
    (shorter : ∀ m < n, ∀ {a b : List ℕ} {r : ℕ}, a.length = m → a.Nodup →
      Play a r b → r < 2 ^ (m - 1))
    (history : Play a j (x :: b)) (whole : (x :: (b ++ z :: t)).Nodup)
    (len : (x :: (b ++ z :: t)).length = n) (future : Play (x :: (b ++ z :: t)) k l) :
    j + k + 2 ^ b.length ≤ 2 ^ (n - 1) := by
  have prefix_bound {a b t : List ℕ} {j x : ℕ} (hist : Play a j (x :: b))
      (nd : (x :: (b ++ z :: t)).Nodup) (size : (x :: (b ++ z :: t)).length = n) :
      j < 2 ^ b.length ∧ 2 ^ b.length * 2 ≤ 2 ^ (n - 1) := by
    simp only [length_cons, length_append] at size
    have start := (perm hist).nodup_iff.mpr
      (show (x :: b).Nodup from List.Nodup.of_append_left (l₂ := z :: t) nd)
    have le := shorter (b.length + 1) (by omega) (perm hist).length_eq start hist
    rw [Nat.add_sub_cancel] at le
    exact ⟨le, by rw [← pow_succ]; exact Nat.pow_le_pow_right (by decide) (by omega)⟩
  induction k generalizing a b t j x with
  | zero =>
    obtain ⟨le, cap⟩ := prefix_bound history whole len
    omega
  | succ k ih =>
    obtain ⟨le, cap⟩ := prefix_bound history whole len
    simp only [length_cons, length_append] at len
    generalize ht : b ++ z :: t = s at future
    cases future with
    | @step _ y _ u v _ pos rest =>
      rcases append_eq_append_iff.mp ht with ⟨w, hu, he⟩ | ⟨w, hb, he⟩
      · cases w with
        | nil =>
          simp only [nil_append, cons.injEq] at he
          rcases he with ⟨rfl, rfl⟩
          have zero := stops rest (by
            simp only [append_nil] at hu
            subst u
            simp only [length_cons, length_append]
            omega)
          omega
        | cons r w =>
          -- The move reaches past z, so a new phase starts with one more ball.
          simp only [cons_append, cons.injEq] at he
          obtain ⟨e, ht'⟩ := he
          subst u r
          rw [append_assoc, cons_append] at rest
          rw [ht'] at whole len
          have move : Play (x :: (b ++ z :: (w ++ y :: v))) 1
              (y :: x :: (b ++ z :: (w ++ v))) := by
            have jump : Play (x :: ((b ++ z :: w) ++ y :: v)) 1
                (y :: x :: ((b ++ z :: w) ++ v)) := .step pos (.stop _)
            simpa only [append_assoc, cons_append] using jump
          have new := (perm move).nodup_iff.mp whole
          have bound := ih (.stop (y :: x :: b)) new (by simp at len ⊢; omega) rest
          rw [length_cons, pow_succ] at bound
          omega
      · cases w with
        | nil =>
          simp only [append_nil] at hb
          subst u
          simp only [nil_append, cons.injEq] at he
          obtain ⟨hy, hv⟩ := he
          subst y v
          have zero := stops rest (by simp; omega)
          omega
        | cons r w =>
          -- The move stays ahead of z and extends the current prefix game.
          simp only [cons_append, cons.injEq] at he
          obtain ⟨hy, hv⟩ := he
          subst r v b
          rw [← append_assoc] at rest
          have step : Play (x :: (u ++ y :: w)) 1 (y :: x :: (u ++ w)) :=
            .step pos (.stop _)
          have move := extend step (z :: t)
          simp only [cons_append, append_assoc] at move
          simp only [cons_append, append_assoc] at whole
          have after : (y :: (x :: (u ++ w) ++ z :: t)).Nodup := by
            simpa only [cons_append, append_assoc] using (perm move).nodup_iff.mp whole
          have bound := ih (join history step) after (by simp at len ⊢; omega) rest
          simp only [length_append, length_cons] at bound ⊢
          rw [show u.length + (w.length + 1) = u.length + w.length + 1 by omega]
          omega

lemma upper (len : a.length = n) (nd : a.Nodup) (h : Play a k l) :
    k < 2 ^ (n - 1) := by
  induction n using Nat.strong_induction_on generalizing a k l with
  | ind n ih =>
    by_cases hn : n = 0
    · rw [hn] at len ⊢
      rw [List.length_eq_zero_iff] at len
      subst a
      cases h
      decide
    obtain ⟨z, hz, bad⟩ := inactive nd len (by omega)
    obtain ⟨s, t, rfl⟩ := mem_iff_append.mp hz
    cases s with
    | nil =>
      simp only [nil_append, length_cons] at len h
      rw [stops h (by omega)]
      exact Nat.two_pow_pos _
    | cons x b =>
      have le := phase bad ih (.stop (x :: b)) nd len h
      have := Nat.two_pow_pos b.length
      omega

/-- The list i, i-1, ..., 1. -/
def down : ℕ → List ℕ
  | 0 => []
  | i + 1 => (i + 1) :: down i

lemma down_length (i : ℕ) : (down i).length = i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [down, length_cons, ih]

/-- With k+1 at the head and z as a marker, each jump to the last ball
starts a smaller copy of the same play. -/
lemma construction (k z : ℕ) :
    Play ((k + 1) :: z :: down k) (2 ^ (k + 1) - 1) (z :: down (k + 1)) := by
  induction k using Nat.strong_induction_on generalizing z with
  | ind k ih =>
    have stages (i : ℕ) (r : List ℕ) (eq : down k = r ++ down i) :
        Play ((k + 1) :: z :: down k) (2 ^ (i + 1) - 2)
          ((k + 1) :: (down i ++ z :: r)) := by
      induction i generalizing r with
      | zero =>
        rw [down, append_nil] at eq
        subst r
        exact .stop _
      | succ i step =>
        have prev := step (r ++ [i + 1]) (by rw [append_assoc, eq, down]; rfl)
        have len := congrArg length eq
        rw [down_length, length_append, down_length] at len
        have jump : Play ((k + 1) :: (down i ++ z :: (r ++ [i + 1]))) 1
            ((i + 1) :: (k + 1) :: (down i ++ z :: r)) := by
          have e : (k + 1) = (down i ++ z :: r).length + 1 := by
            rw [length_append, down_length, length_cons]
            omega
          have move : Play ((k + 1) :: ((down i ++ z :: r) ++ [i + 1])) 1
              ((i + 1) :: (k + 1) :: ((down i ++ z :: r) ++ [])) := .step e (.stop _)
          simpa only [append_assoc, cons_append, append_nil] using move
        have sub := extend (ih i (by omega) (k + 1)) (z :: r)
        simp only [cons_append] at sub
        have run := join (join prev jump) sub
        rw [show 2 ^ (i + 1 + 1) - 2 =
          2 ^ (i + 1) - 2 + 1 + (2 ^ (i + 1) - 1) by
            rw [pow_succ, pow_succ]; have := Nat.two_pow_pos i; omega]
        exact run
    have final : Play ((k + 1) :: (down k ++ [z])) 1 (z :: down (k + 1)) := by
      rw [down]
      have e := Play.step (x := k + 1) (b := down k) (y := z) (t := [])
        (by rw [down_length]) (.stop _)
      simpa using e
    have run := join (stages k [] rfl) final
    rw [show 2 ^ (k + 1) - 1 = 2 ^ (k + 1) - 2 + 1 by
      rw [pow_succ]; have := Nat.two_pow_pos k; omega]
    exact run

lemma labels (k : ℕ) : (0 :: down k) ~ range (k + 1) := by
  induction k with
  | zero => exact .refl _
  | succ k ih =>
    rw [down, range_succ]
    exact (Perm.swap _ _ _).trans
      ((ih.cons _).trans (perm_append_singleton _ _).symm)

public theorem solution (n : ℕ) (hn : 0 < n) :
    IsGreatest {k | ∃ a t : List ℕ, a ~ range n ∧ Play a k (0 :: t)} (2 ^ (n - 1) - 1) := by
  constructor
  · match n with
    | 0 => omega
    | 1 => exact ⟨[0], [], .refl _, .stop _⟩
    | k + 2 =>
      have run := construction k 0
      exact ⟨_, _, (perm run).trans (labels (k + 1)), run⟩
  · rintro k ⟨a, t, p, play⟩
    have lt := upper (p.length_eq.trans (length_range (n := n)))
      (p.nodup_iff.mpr nodup_range) play
    omega

end Bariz.Turkey.TST2026.P2
