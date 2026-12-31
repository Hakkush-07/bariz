module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic.Linarith

/-!
# Turkey Mathematical Olympiad 2021, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2751573p24027690)

## Restatement

Initially box $A$ contains $29$ marbles of different colours and box $B$
is empty. In each move we transfer a nonempty set of marbles from one
box to the other, alternately from $A$ and $B$, starting with $A$.
What is the maximum number of moves if we never transfer the same set twice?

## Solution

**Answer.** $2^{29}-2$.

Suppose we used all $2^n-1$ nonempty subsets of $n\ge2$ marbles.
Each marble would move $2^{n-1}$ times, hence end up back in $A$.
But the last move, being odd-numbered, puts marbles in $B$.

We show by induction that we can use every nonempty set except $\{a\}$,
ending with just $a$ in $B$. For two marbles $a,b$, transfer both and
bring $b$ back.

Now add a new marble $x$. First play the old sequence, leaving $x$ in
$A$. Since the sequence has even length, we can next send $x$ to $B$
and bring $\{a,x\}$ back to $A$. All marbles are now in $A$.

Play the old sequence again, this time including $x$ in every move.
This is possible since the direction alternates. The new marble returns
to $A$ and again only $a$ ends in $B$. The sets containing $x$ that
this second sequence misses are precisely $\{x\}$ and $\{a,x\}$, both
used between the two sequences. This completes the induction. $\square$
-/

namespace Bariz.Turkey.MO2021.P1

open Finset

variable {α : Type} [DecidableEq α]

/-- The state is the set in the box from which the next move must be made.
After moving t from A, the other box contains (U \ A) ∪ t. The inductive
steps give the order of play, and M records the distinct sets transferred. -/
public inductive Play (U : Finset α) :
    Finset α → Finset (Finset α) → Finset α → Prop where
  | stop (A) : Play U A ∅ A
  | move {A t M B} (nonempty : t.Nonempty) (legal : t ⊆ A) (fresh : t ∉ M)
      (rest : Play U ((U \ A) ∪ t) M B) : Play U A (insert t M) B

variable {U A B C : Finset α} {M L : Finset (Finset α)}

private def allowed (U : Finset α) := U.powerset.erase ∅

private lemma size (U : Finset α) : (allowed U).card = 2 ^ U.card - 1 := by
  rw [allowed, card_erase_of_mem (mem_powerset.mpr (empty_subset _)), card_powerset]

private lemma next_sub {t : Finset α} (sub : A ⊆ U) (legal : t ⊆ A) :
    (U \ A) ∪ t ⊆ U := union_subset sdiff_subset (legal.trans sub)

namespace Play

private lemma sets (p : Play U A M B) (sub : A ⊆ U) : M ⊆ allowed U := by
  induction p with
  | stop => exact empty_subset _
  | move ne le _ _ ih =>
    exact insert_subset (mem_erase.mpr ⟨ne.ne_empty, mem_powerset.mpr (le.trans sub)⟩)
      (ih (next_sub sub le))

private lemma ends (p : Play U A M B) (sub : A ⊆ U) (ne : A.Nonempty) :
    B.Nonempty ∧ B ⊆ U := by
  induction p with
  | stop => exact ⟨ne, sub⟩
  | move ht le _ _ ih => exact ih (next_sub sub le) (ht.mono subset_union_right)

/-- The marble changes its position relative to the next box precisely
on those moves which leave the marble behind. -/
private lemma parity (p : Play U A M B) {x : α} (hx : x ∈ U) :
    x ∈ B ↔ if (M.filter (x ∉ ·)).card % 2 = 0 then x ∈ A else x ∉ A := by
  induction p with
  | stop => simp
  | @move A t M B ne le fresh rest ih =>
    rw [ih, filter_insert]
    by_cases ht : x ∈ t
    · simp [ht, le ht]
    · have hf : t ∉ M.filter (x ∉ ·) := fun h => fresh (mem_filter.mp h).1
      rw [ite_eq_left ht, card_insert_of_notMem hf]
      simp only [mem_union, mem_sdiff, hx, true_and, ht, or_false]
      split_ifs <;> first | omega | simp

private lemma append (p : Play U A M B) (q : Play U B L C) (dis : Disjoint M L) :
    Play U A (M ∪ L) C := by
  induction p with
  | stop => simpa using q
  | @move A t M B ne le fresh rest ih =>
    obtain ⟨tl, ml⟩ := disjoint_insert_left.mp dis
    rw [insert_union]
    exact move ne le (fun h => (mem_union.mp h).elim fresh tl) (ih q ml)

end Play

lemma upper (hu : 2 ≤ U.card) (p : Play U U M B) : M.card ≤ 2 ^ U.card - 2 := by
  have sub := p.sets Subset.rfl
  have strict : M ⊂ allowed U := by
    refine ⟨sub, ?_⟩
    intro rev
    have eq := Subset.antisymm sub rev
    obtain ⟨⟨x, hx⟩, bu⟩ := p.ends Subset.rfl (card_pos.mp (by omega))
    have u := bu hx
    have skip : M.filter (x ∉ ·) = allowed (U.erase x) := by
      rw [eq]
      ext t
      simp only [mem_filter, allowed, mem_erase, mem_powerset]
      constructor
      · rintro ⟨⟨ne, tu⟩, nx⟩
        exact ⟨ne, fun y hy => mem_erase.mpr ⟨fun h => nx (h ▸ hy), tu hy⟩⟩
      · rintro ⟨ne, tsub⟩
        exact ⟨⟨ne, tsub.trans (erase_subset _ _)⟩, fun h => notMem_erase _ _ (tsub h)⟩
    have h := (p.parity u).mp hx
    rw [skip, size, card_erase_of_mem u, show U.card - 1 = U.card - 2 + 1 by omega,
      pow_succ] at h
    have pos := Nat.two_pow_pos (U.card - 2)
    rw [ite_eq_right (by omega)] at h
    exact h u
  have := card_lt_card strict
  rw [size] at this
  omega

/-- If the new marble is never moved, the box containing it alternates
between being the source and the destination. We arrange that it finishes
in the next source box. -/
private def idle (x : α) (A : Finset α) (M : Finset (Finset α)) :=
  if M.card % 2 = 0 then insert x A else A

private lemma Play.leave {x : α} (p : Play U A M B) (hx : x ∉ U) (sub : A ⊆ U) :
    Play (insert x U) (idle x A M) M (insert x B) := by
  induction p with
  | stop => simpa [idle] using Play.stop (U := insert x U) (insert x _)
  | @move A t M B ne le fresh rest ih =>
    have legal : t ⊆ idle x A (insert t M) := by
      unfold idle
      split
      · exact le.trans (subset_insert _ _)
      · exact le
    refine Play.move ne legal fresh ?_
    have same : (insert x U \ idle x A (insert t M)) ∪ t = idle x ((U \ A) ∪ t) M := by
      have xa : x ∉ A := fun h => hx (sub h)
      have xt : x ∉ t := fun h => xa (le h)
      unfold idle
      rw [card_insert_of_notMem fresh]
      ext y
      by_cases eq : y = x
      · subst y
        split_ifs <;> first | omega | simp [xa, xt, hx]
      · split_ifs <;> simp [eq]
    rw [same]
    exact ih (next_sub sub le)

/-- Alternatively, the new marble can travel on every move. -/
private lemma Play.carry {x : α} (p : Play U A M B) (hx : x ∉ U) (sub : A ⊆ U) :
    Play (insert x U) (insert x A) (M.image (insert x)) (insert x B) := by
  induction p with
  | stop => simp only [image_empty]; exact Play.stop _
  | @move A t M B ne le fresh rest ih =>
    rw [image_insert]
    refine Play.move (insert_nonempty _ _) (insert_subset_insert x le) ?_ ?_
    · intro bad
      obtain ⟨s, hs, eq⟩ := mem_image.mp bad
      have ss := (mem_powerset.mp (mem_erase.mp (rest.sets (next_sub sub le) hs)).2)
      have xs : x ∉ s := fun e => hx (ss e)
      have xt : x ∉ t := fun e => hx (sub (le e))
      have e := congrArg (fun v : Finset α => v.erase x) eq
      rw [erase_insert xs, erase_insert xt] at e
      exact fresh (e ▸ hs)
    · have e : (insert x U \ insert x A) ∪ insert x t = insert x ((U \ A) ∪ t) := by
        ext y
        by_cases eq : y = x <;> simp [eq]
      rw [e]
      exact ih (next_sub sub le)

private def moves (U : Finset α) (a : α) := (allowed U).erase {a}

private lemma mem_moves {a : α} {s : Finset α} :
    s ∈ moves U a ↔ s ≠ {a} ∧ s ≠ ∅ ∧ s ⊆ U := by
  simp only [moves, allowed, mem_erase, mem_powerset]

private lemma number {a : α} (ha : a ∈ U) : (moves U a).card = 2 ^ U.card - 2 := by
  have h : {a} ∈ allowed U :=
    mem_erase.mpr ⟨singleton_ne_empty _, mem_powerset.mpr (singleton_subset_iff.mpr ha)⟩
  rw [moves, card_erase_of_mem h, size]
  omega

private lemma split_moves {a x : α} (ha : a ∈ U) (hx : x ∉ U) :
    moves (insert x U) a = moves U a ∪
      insert {x} (insert {x, a} ((moves U a).image (insert x))) := by
  have ne : x ≠ a := fun e => hx (e ▸ ha)
  ext s
  rw [mem_moves, mem_union, mem_insert, mem_insert, mem_image]
  constructor
  · rintro ⟨sa, nonempty, sub⟩
    by_cases xs : x ∈ s
    · right
      have eq := insert_erase xs
      by_cases h : s.erase x = ∅
      · exact Or.inl (by rw [h] at eq; exact eq.symm)
      right
      by_cases h' : s.erase x = {a}
      · exact Or.inl (by rw [h'] at eq; exact eq.symm)
      refine Or.inr ⟨s.erase x, mem_moves.mpr ⟨h', h, ?_⟩, eq⟩
      intro y hy
      exact (mem_insert.mp (sub (mem_erase.mp hy).2)).resolve_left (mem_erase.mp hy).1
    · left
      refine mem_moves.mpr ⟨sa, nonempty, ?_⟩
      intro y hy
      exact (mem_insert.mp (sub hy)).resolve_left (fun e => xs (e ▸ hy))
  · have add (s : Finset α) (h : s ⊆ U) :
        insert x s ≠ ({a} : Finset α) ∧ insert x s ≠ ∅ ∧ insert x s ⊆ insert x U :=
      ⟨fun e => ne (mem_singleton.mp (e ▸ mem_insert_self x s)),
        (insert_nonempty _ _).ne_empty, insert_subset_insert _ h⟩
    rintro (old | rfl | rfl | ⟨s, hs, rfl⟩)
    · obtain ⟨sa, pos, sub⟩ := mem_moves.mp old
      exact ⟨sa, pos, sub.trans (subset_insert _ _)⟩
    · exact add ∅ (empty_subset _)
    · exact add _ (singleton_subset_iff.mpr ha)
    · exact add _ (mem_moves.mp hs).2.2

/-- Repeat the old sequence twice, inserting two moves between the copies. -/
private lemma extend {a x : α} (ha : a ∈ U) (hx : x ∉ U)
    (p : Play U U (moves U a) (U.erase a)) :
    Play (insert x U) (insert x U) (moves (insert x U) a) ((insert x U).erase a) := by
  have ne : x ≠ a := fun h => hx (h ▸ ha)
  have even : (moves U a).card % 2 = 0 := by
    have nz := card_pos.mpr (show U.Nonempty from ⟨a, ha⟩)
    rw [number ha, show U.card = U.card - 1 + 1 by omega, pow_succ]
    omega
  have first := p.leave hx Subset.rfl
  rw [idle, ite_eq_left even] at first
  have second := p.carry hx Subset.rfl
  -- Removing x from any move of the second copy recovers an old move.
  have strip {t : Finset α} (ht : t ∈ (moves U a).image (insert x)) :
      t.erase x ∈ moves U a := by
    obtain ⟨s, hs, rfl⟩ := mem_image.mp ht
    rw [erase_insert (fun h => hx ((mem_moves.mp hs).2.2 h))]
    exact hs
  have e₁ : (insert x U \ insert x (U.erase a)) ∪ {x} = {x, a} := by
    ext z
    by_cases h : z = x
    · simp [h]
    by_cases g : z = a
    · simp [g, ha, ne.symm]
    simp [h, g]
  have e₂ : (insert x U \ {x, a}) ∪ {x, a} = insert x U :=
    sdiff_union_of_subset (insert_subset_insert x (singleton_subset_iff.mpr ha))
  have eq : (insert x U).erase a = insert x (U.erase a) := by
    ext z
    by_cases h : z = x <;> simp [h, ne]
  rw [split_moves ha hx, eq]
  refine first.append ?_ ?_
  · refine Play.move (singleton_nonempty _) (singleton_subset_iff.mpr (mem_insert_self ..)) ?_ ?_
    · intro bad
      rcases mem_insert.mp bad with h | h
      · have ha' : a ∈ ({x} : Finset α) := by rw [h]; simp
        exact ne.symm (mem_singleton.mp ha')
      · have := strip h
        simp [mem_moves] at this
    · rw [e₁]
      refine Play.move (insert_nonempty ..) Subset.rfl ?_ ?_
      · intro bad
        have := strip bad
        rw [erase_insert (by simp [ne] : x ∉ ({a} : Finset α))] at this
        exact (mem_moves.mp this).1 rfl
      · rw [e₂]
        exact second
  · refine disjoint_left.mpr ?_
    intro t ht hb
    apply hx
    apply (mem_moves.mp ht).2.2
    rcases mem_insert.mp hb with rfl | hb
    · exact mem_singleton_self _
    rcases mem_insert.mp hb with rfl | hb
    · exact mem_insert_self ..
    obtain ⟨s, _, rfl⟩ := mem_image.mp hb
    exact mem_insert_self ..

/-- Transfer both marbles, then return the one different from a. -/
private lemma two {a x : α} (ne : x ≠ a) :
    Play {x, a} {x, a} (moves {x, a} a) (({x, a} : Finset α).erase a) := by
  have small : moves {a} a = ∅ := by
    apply card_eq_zero.mp
    rw [number (mem_singleton_self a), card_singleton]
    decide
  have xn : x ∉ ({a} : Finset α) := by simp [ne]
  have eq : ({x, a} : Finset α).erase a = {x} := by
    ext y
    by_cases h : y = x <;> simp [h, ne]
  rw [split_moves (mem_singleton_self a) xn, small, empty_union, image_empty,
    insert_comm ({x} : Finset α), eq]
  refine Play.move (insert_nonempty ..) Subset.rfl ?_ ?_
  · intro bad
    have h := (mem_insert.mp bad).resolve_right (notMem_empty _)
    have ax : a ∈ ({x} : Finset α) := by rw [← h]; simp
    exact ne.symm (mem_singleton.mp ax)
  · rw [sdiff_self, bot_eq_empty, empty_union]
    refine Play.move (singleton_nonempty _) (singleton_subset_iff.mpr (mem_insert_self ..))
      (notMem_empty _) ?_
    rw [sdiff_self, bot_eq_empty, empty_union]
    exact Play.stop _

private lemma construction {a : α} (ha : a ∈ U) (hu : 2 ≤ U.card) :
    Play U U (moves U a) (U.erase a) := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    obtain ⟨x, hx, ne⟩ := exists_mem_ne (show 1 < U.card by omega) a
    by_cases n : U.card = 2
    · have sub : ({x, a} : Finset α) ⊆ U := insert_subset hx (singleton_subset_iff.mpr ha)
      have eq := eq_of_subset_of_card_le sub (by rw [n, card_pair ne])
      rw [← eq]
      exact two ne
    · have ha' := mem_erase.mpr ⟨ne.symm, ha⟩
      have p := ih _ (erase_ssubset hx) ha' (by rw [card_erase_of_mem hx]; omega)
      have q := extend ha' (notMem_erase x U) p
      rwa [insert_erase hx] at q

public theorem maximum (U : Finset α) (hu : 2 ≤ U.card) :
    IsGreatest {k | ∃ M B, Play U U M B ∧ M.card = k} (2 ^ U.card - 2) := by
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < U.card by omega)
  refine ⟨⟨_, _, construction ha hu, number ha⟩, ?_⟩
  rintro k ⟨M, B, p, rfl⟩
  exact upper hu p

public theorem solution :
    IsGreatest {k | ∃ M B, Play (range 29) (range 29) M B ∧ M.card = k} (2 ^ 29 - 2) := by
  simpa only [card_range] using maximum (range 29) (by simp)

end Bariz.Turkey.MO2021.P1
