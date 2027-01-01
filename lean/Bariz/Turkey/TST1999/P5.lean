module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Bounds.Defs
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Tactic.FinCases

/-!
# Turkey Team Selection Test 1999, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h486993p2728785)

## Restatement

Each of $A,B,C,D,E,F$ knows a different piece of gossip. They talk by
telephone, one pair at a time. In each call the two people tell each
other everything they know. Find the minimum number of calls needed
for everyone to know all six pieces of gossip.

## Solution

**Answer.** Eight. For example, use
$$
AE,\ BF,\ AB,\ CD,\ AC,\ BD,\ AE,\ BF.
$$
After the sixth call $A,B,C,D$ know everything. The last two calls
bring $E,F$ up to date.

Suppose seven calls suffice. A given piece of gossip can gain at most
one new listener per call. So everyone must take part in the first
three calls, since otherwise that person's news would have only four
calls left in which to reach five others.

Thus the first three calls form three disjoint pairs. The fourth call
misses one of these pairs. After it, a piece of gossip originating
in that pair is still known to just two people. The remaining three
calls cannot get it to the other four. $\square$
-/

namespace Bariz.Turkey.TST1999.P5

open Finset

public abbrev Group := Finset (Fin 6)

/-- Follow a single item of news. The state is the set of people who know it. -/
@[expose] public def pass (S c : Group) :=
  if Disjoint S c then S else S ∪ c

@[expose] public def Works (L : List Group) : Prop :=
  (∀ c ∈ L, #c = 2) ∧ ∀ i : Fin 6, L.foldl pass {i} = univ

private lemma speed (L : List Group) (calls : ∀ c ∈ L, #c = 2) (S : Group) :
    #(L.foldl pass S) ≤ #S + L.length := by
  induction L generalizing S with
  | nil => simp
  | cons c L ih =>
    have step : #(pass S c) ≤ #S + 1 := by
      unfold pass
      split
      · omega
      · rename_i touch
        have ne : #(S ∩ c) ≠ 0 := fun e => touch
          (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp e))
        have := card_union_add_card_inter S c
        have := calls c (by simp)
        omega
    have := ih (fun x hx => calls x (List.mem_cons_of_mem _ hx)) (pass S c)
    rw [List.foldl_cons, List.length_cons]
    omega

private lemma skip {S c T : Group} (h : S ⊆ T) (e : Disjoint T c) : pass S c ⊆ T := by
  rwa [pass, ite_eq_left (e.mono_left h)]

private lemma within {S T : Group} (h : S ⊆ T) : pass S T ⊆ T := by
  unfold pass
  split
  · exact h
  · exact union_subset h (by rfl)

private lemma missed {a b c d : Group} (ab : Disjoint a b) (ac : Disjoint a c)
    (bc : Disjoint b c) (two : #d = 2) :
    Disjoint a d ∨ Disjoint b d ∨ Disjoint c d := by
  by_contra! all
  obtain ⟨x, hx, xd⟩ := not_disjoint_iff.mp all.1
  obtain ⟨y, hy, yd⟩ := not_disjoint_iff.mp all.2.1
  obtain ⟨z, hz, zd⟩ := not_disjoint_iff.mp all.2.2
  have : 2 < #d := two_lt_card.mpr ⟨x, xd, y, yd, z, zd,
    fun e => disjoint_left.mp ab (e ▸ hx) hy, fun e => disjoint_left.mp ac (e ▸ hx) hz,
    fun e => disjoint_left.mp bc (e ▸ hy) hz⟩
  omega

private lemma lower {L : List Group} (h : Works L) : 8 ≤ L.length := by
  by_contra! fast
  obtain ⟨calls, done⟩ := h
  have base := speed L calls {0}
  rw [done, card_univ, Fintype.card_fin, card_singleton] at base
  obtain _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, tail⟩⟩⟩⟩ := L <;>
    simp only [List.length_nil, List.length_cons] at fast base <;> try omega
  have ha := calls a (by simp)
  have hb := calls b (by simp)
  have hc := calls c (by simp)
  have hd := calls d (by simp)
  have cover : a ∪ b ∪ c = univ := by
    apply eq_univ_of_forall
    intro i
    by_contra out
    simp only [mem_union, not_or] at out
    have e := speed (d :: tail) (fun x hx => calls x (by simp at hx ⊢; tauto)) {i}
    have eq : (d :: tail).foldl pass {i} = univ := by
      simpa [pass, out.1.1, out.1.2, out.2] using done i
    rw [eq, card_univ, Fintype.card_fin, card_singleton, List.length_cons] at e
    omega
  have size : #(a ∪ b ∪ c) = 6 := by rw [cover]; simp
  have := card_union_le a b
  have := card_union_le (a ∪ b) c
  have ab : Disjoint a b := card_union_eq_card_add_card.mp (by omega)
  obtain ⟨ac, bc⟩ := disjoint_union_left.mp
    (show Disjoint (a ∪ b) c from card_union_eq_card_add_card.mp (by omega))
  have slow (pair : Group) (two : #pair = 2)
      (stuck : ∀ S ⊆ pair, pass (pass (pass (pass S a) b) c) d ⊆ pair) : False := by
    obtain ⟨i, hi⟩ := card_pos.mp (show 0 < #pair by omega)
    have e := speed tail (fun x hx => calls x (by simp [hx]))
      (pass (pass (pass (pass {i} a) b) c) d)
    have le := card_le_card (stuck {i} (singleton_subset_iff.mpr hi))
    have eq := done i
    simp only [List.foldl_cons] at eq
    rw [eq, card_univ, Fintype.card_fin] at e
    omega
  rcases missed ab ac bc hd with m | m | m
  · exact slow a ha fun _ h => skip (skip (skip (within h) ab) ac) m
  · exact slow b hb fun _ h => skip (skip (within (skip h ab.symm)) bc) m
  · exact slow c hc fun _ h => skip (within (skip (skip h ac.symm) bc.symm)) m

public theorem solution : IsLeast {n : ℕ | ∃ L : List Group, L.length = n ∧ Works L} 8 := by
  constructor
  · refine ⟨[{0, 4}, {1, 5}, {0, 1}, {2, 3}, {0, 2}, {1, 3}, {0, 4}, {1, 5}], rfl, ?_, ?_⟩
    · intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · intro i
      fin_cases i <;> decide
  · rintro _ ⟨L, rfl, h⟩
    exact lower h

end Bariz.Turkey.TST1999.P5
