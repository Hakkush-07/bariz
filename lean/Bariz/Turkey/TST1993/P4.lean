module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 1993, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h416876p2348810)

## Restatement

There are $v$ towns and $e$ two-way roads, with at most one road between
any two towns. Prove both statements.

(a) If $e<v-1$, some two towns cannot be reached from one another.

(b) If $2e>(v-1)(v-2)$, one can travel between any two towns.

## Solution

(a) Begin with one town. As long as some town has not been reached,
a connected network has a road from a reached town to an unreached
one. Taking one such road at a time gives $v-1$ different roads.

(b) Suppose the network is disconnected. In the complementary network
every two towns in different components are directly joined. Two towns
in the same component can travel via any town in another component.
So the complement is connected and by (a) it has at least $v-1$ roads.
Thus
$$
e\le\binom v2-(v-1)=\frac{(v-1)(v-2)}2,
$$
a contradiction. $\square$
-/

namespace Bariz.Turkey.TST1993.P4

open SimpleGraph Finset

private lemma together {v : ℕ} (G : SimpleGraph (Fin v)) :
    Nat.card G.edgeSet + Nat.card (Gᶜ).edgeSet = v.choose 2 := by
  classical
  have h := card_union_add_card_inter G.edgeFinset (Gᶜ).edgeFinset
  rw [← edgeFinset_sup, ← edgeFinset_inf] at h
  simp only [edgeFinset_card, ← Nat.card_eq_fintype_card] at h
  rw [sup_compl_eq_top, inf_compl_eq_bot] at h
  have top : Nat.card (⊤ : SimpleGraph (Fin v)).edgeSet = v.choose 2 := by
    rw [Nat.card_eq_fintype_card, ← edgeFinset_card,
      card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  have bot : Nat.card (⊥ : SimpleGraph (Fin v)).edgeSet = 0 := by
    rw [Nat.card_eq_fintype_card, ← edgeFinset_card, edgeFinset_bot, card_empty]
  rw [top, bot, Nat.add_zero] at h
  exact h.symm

public theorem solution (v : ℕ) (G : SimpleGraph (Fin v)) :
    (Nat.card G.edgeSet < v - 1 → ∃ x y, ¬ G.Reachable x y) ∧
    (2 * Nat.card G.edgeSet > (v - 1) * (v - 2) → ∀ x y, G.Reachable x y) := by
  constructor
  · intro small
    by_contra! all
    have : Nonempty (Fin v) := ⟨⟨0, by omega⟩⟩
    have h : G.Connected := ⟨all⟩
    have bound := h.card_vert_le_card_edgeSet_add_one
    rw [Nat.card_fin] at bound
    omega
  · intro many x y
    have : Nonempty (Fin v) := ⟨x⟩
    rcases G.connected_or_connected_compl with h | h
    · exact h x y
    have bound := h.card_vert_le_card_edgeSet_add_one
    rw [Nat.card_fin] at bound
    have sum := together G
    rw [Nat.choose_two_right] at sum
    rcases v with _ | _ | v
    · exact Fin.elim0 x
    · omega
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero] at sum many
    have id : (v + 1 + 1) * (v + 1) = (v + 1) * v + 2 * (v + 1) := by ring
    omega

end Bariz.Turkey.TST1993.P4
