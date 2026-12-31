module

public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Order.Bounds.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.ByContra

/-!
# Turkey EGMO Team Selection Test 2019, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2193382p16451393)

## Restatement

There are $2019$ stones in $k$ nonempty piles. In each move we may
split a pile into two nonempty piles or remove a pile. Find the largest
$k$ for which, whatever the initial distribution, we can obtain $k$
piles of pairwise different sizes in finitely many moves.

## Solution

**Answer.** $45$.

We will set aside piles of sizes $45,44,\ldots,1$ in that order.
Initially the average size is greater than $44$. When we need a pile
of size $i$, there are at most $45$ piles left to work with, containing
at least
$$
2019-45(45-i)>45(i-1)
$$
stones. Thus one of them has at least $i$ stones. Set aside exactly
$i$ stones from it, splitting the pile if necessary. Finally remove
all the unused piles.

For $k\ge46$, we can distribute the stones so that no pile has more
than $44$ stones, since $46\cdot44\ge2019$. No move can increase the
largest size, so we cannot get $k$ different sizes. $\square$
-/

namespace Bariz.Turkey.GTST2019.P6

open Multiset

/-- A multiset records one size for each pile, allowing repeated sizes. -/
public inductive Reach : Multiset ℕ → Multiset ℕ → Prop
  | stop (s) : Reach s s
  | drop {s t} (a : ℕ) (h : Reach s t) : Reach (a ::ₘ s) t
  | split {s t} {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : Reach (a ::ₘ b ::ₘ s) t) :
      Reach ((a + b) ::ₘ s) t

@[expose] public def Works (k : ℕ) : Prop :=
  1 ≤ k ∧ k ≤ 2019 ∧ ∀ s : Multiset ℕ, s.card = k → s.sum = 2019 →
    (∀ a ∈ s, 0 < a) → ∃ t, Reach s t ∧ t.card = k ∧ t.Nodup

private lemma save {s t : Multiset ℕ} (h : Reach s t) (i : ℕ) :
    Reach (i ::ₘ s) (i ::ₘ t) := by
  induction h with
  | stop => exact .stop _
  | drop a _ ih => rw [cons_swap]; exact .drop a ih
  | @split s t a b ha hb _ ih =>
    rw [cons_swap]
    apply Reach.split ha hb
    rw [cons_swap b i, cons_swap a i]
    exact ih

private lemma empty (s : Multiset ℕ) : Reach s 0 := by
  induction s using Multiset.induction_on with
  | empty => exact .stop _
  | cons a s ih => exact .drop a ih

private lemma total {s : Multiset ℕ} {i : ℕ} (h : ∀ a ∈ s, a ≤ i) :
    s.sum ≤ s.card * i := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have := ih (fun b hb => h b (mem_cons_of_mem hb))
    have := h a (mem_cons_self ..)
    rw [sum_cons, card_cons, Nat.succ_mul]
    omega

private lemma extract (i : ℕ) (hi : i ≤ 45) (s : Multiset ℕ)
    (count : s.card ≤ 45) (mass : 2019 ≤ s.sum + 45 * (45 - i)) :
    ∃ t, Reach s t ∧ t.card = i ∧ t.Nodup ∧ ∀ a ∈ t, a ≤ i := by
  induction i generalizing s with
  | zero => exact ⟨0, empty s, by simp⟩
  | succ i ih =>
    have big : ∃ x ∈ s, i < x := by
      by_contra! none
      have bound := (total none).trans (Nat.mul_le_mul_right i count)
      omega
    obtain ⟨x, hx, gt⟩ := big
    obtain ⟨u, rfl⟩ := exists_cons_of_mem hx
    rw [card_cons] at count
    rw [sum_cons] at mass
    have take (v : Multiset ℕ) (cv : v.card ≤ 45) (mv : x + u.sum = i+1 + v.sum)
        (step : ∀ t, Reach ((i+1) ::ₘ v) t → Reach (x ::ₘ u) t) :
        ∃ t, Reach (x ::ₘ u) t ∧ t.card = i+1 ∧ t.Nodup ∧ ∀ a ∈ t, a ≤ i+1 := by
      obtain ⟨t, ht, ct, nd, small⟩ := ih (by omega) v cv (by omega)
      have out : i+1 ∉ t := fun h => Nat.not_succ_le_self i (small _ h)
      refine ⟨_, step _ (save ht _), by rw [card_cons, ct], nodup_cons.mpr ⟨out, nd⟩, ?_⟩
      intro a ha
      rcases mem_cons.mp ha with rfl | old
      · exact le_rfl
      · exact Nat.le_succ_of_le (small a old)
    by_cases same : x = i+1
    · subst x
      exact take u (by omega) rfl (fun _ h => h)
    · apply take ((x-(i+1)) ::ₘ u) (by rw [card_cons]; omega) (by rw [sum_cons]; omega)
      intro t ht
      have := Reach.split (Nat.succ_pos i) (show 0 < x-(i+1) by omega) ht
      rwa [Nat.add_sub_of_le gt] at this

/-- Fill k piles with between one and 44 stones each. -/
private lemma distribute (k n : ℕ) (lo : k ≤ n) (hi : n ≤ 44 * k) :
    ∃ s : Multiset ℕ, s.card = k ∧ s.sum = n ∧ ∀ a ∈ s, 1 ≤ a ∧ a ≤ 44 := by
  induction k generalizing n with
  | zero =>
    have : n = 0 := by omega
    exact ⟨0, by simp [this]⟩
  | succ k ih =>
    let x := min 44 (n - k)
    obtain ⟨s, ck, sn, good⟩ := ih (n-x) (by omega) (by omega)
    refine ⟨x ::ₘ s, by rw [card_cons, ck], by rw [sum_cons, sn]; omega, ?_⟩
    intro a ha
    rcases mem_cons.mp ha with rfl | old
    · omega
    · exact good a old

private lemma small {s t : Multiset ℕ} (h : Reach s t)
    (bound : ∀ a ∈ s, 1 ≤ a ∧ a ≤ 44) : ∀ a ∈ t, 1 ≤ a ∧ a ≤ 44 := by
  induction h with
  | stop => exact bound
  | drop a _ ih => exact ih fun b hb => bound b (mem_cons_of_mem hb)
  | @split s t a b ha hb _ ih =>
    have := bound _ (mem_cons_self ..)
    apply ih
    intro x hx
    simp only [mem_cons] at hx
    rcases hx with rfl | rfl | old
    · omega
    · omega
    · exact bound x (mem_cons_of_mem old)

public theorem solution : IsGreatest {k | Works k} 45 := by
  constructor
  · refine ⟨by decide, by decide, ?_⟩
    intro s count mass _
    obtain ⟨t, h, size, nd, _⟩ := extract 45 le_rfl s count.le (by omega)
    exact ⟨t, h, size, nd⟩
  · rintro k ⟨_, le, h⟩
    by_contra! big
    obtain ⟨s, size, mass, good⟩ := distribute k 2019 le (by omega)
    obtain ⟨t, play, ct, nd⟩ := h s size mass fun a ha => (good a ha).1
    let sizes : Finset ℕ := ⟨t, nd⟩
    have sub : sizes ⊆ Finset.range 45 := fun _ hx =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (small play good _ hx).2)
    have bound : t.card ≤ 45 := (Finset.card_le_card sub).trans (Finset.card_range _).le
    omega

end Bariz.Turkey.GTST2019.P6
