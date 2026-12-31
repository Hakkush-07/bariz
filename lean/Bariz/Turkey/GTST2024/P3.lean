module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin

/-!
# Turkey EGMO Team Selection Test 2024, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3254484p29882970)

## Restatement

The edges of the complete graph $K_{2024}$ are colored with $13$ colors.
Find the least $k$ such that we can always choose $k$ colors whose edges
form a connected spanning subgraph.

## Solution

**Answer.** $7$.

More generally, take $2r+1$ colors and at least $\binom{2r+1}{r}$ vertices.
Split the colors into groups of $r$ and $r+1$. If the first group does not
connect the graph, every edge between distinct components belongs to the
second group. So the second group connects it. Either way $r+1$ colors suffice.

For the converse, assign each $r$-element set of colors to a different vertex.
Give any remaining vertices arbitrary sets of size $r$. Color each edge with
a color outside the union of the sets assigned to its endpoints. This is
possible since their union has size at most $2r$. Each color is used, since
we can split the other $2r$ colors into two sets of size $r$ and look at the
edge joining their vertices.

Now any choice of $r$ colors leaves the vertex assigned that very set isolated.
Since $\binom{13}{6}=1716\le 2024$, the result follows. $\square$
-/

namespace Bariz.Turkey.GTST2024.P3

open Finset

variable {n q r : ℕ}

/-- Color of each unordered edge. Diagonal values are ignored. -/
public structure Coloring (n q : ℕ) where
  color : Fin n → Fin n → Fin q
  symm : ∀ x y, color x y = color y x

@[expose] public def Coloring.keep (c : Coloring n q) (S : Finset (Fin q)) :
    SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ c.color x y ∈ S
  symm := ⟨fun x y h => ⟨h.1.symm, (c.symm x y) ▸ h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

@[expose] public def Guaranteed (n q k : ℕ) : Prop :=
  ∀ c : Coloring n q, (∀ a, ∃ x y, x ≠ y ∧ c.color x y = a) →
    ∃ S : Finset (Fin q), #S = k ∧ (c.keep S).Connected

lemma upper [Nonempty (Fin n)] (hq : q = 2 * r + 1) : Guaranteed n q (r + 1) := by
  intro c _
  obtain ⟨S, _, size⟩ := exists_subset_card_eq
    (show r ≤ #(univ : Finset (Fin q)) by simp; omega)
  rcases (c.keep S).connected_or_connected_compl with h | h
  · obtain ⟨T, sub, ht⟩ := exists_superset_card_eq
      (show #S ≤ r + 1 by omega) (by simp; omega)
    refine ⟨T, ht, h.mono ?_⟩
    exact fun _ _ adj => ⟨adj.1, sub adj.2⟩
  · refine ⟨Sᶜ, by rw [card_compl, Fintype.card_fin]; omega, h.mono ?_⟩
    intro x y adj
    obtain ⟨ne, no⟩ := ((c.keep S).compl_adj x y).mp adj
    exact ⟨ne, mem_compl.mpr (fun hin => no ⟨ne, hin⟩)⟩

/-- Give every vertex an r-set, using every r-set at least once. -/
lemma assign (hr : r ≤ q) (hn : q.choose r ≤ n) :
    ∃ f : Fin n → Finset (Fin q), (∀ x, #(f x) = r) ∧
      ∀ S : Finset (Fin q), #S = r → ∃ x, f x = S := by
  let A := powersetCard r (univ : Finset (Fin q))
  obtain ⟨S, sub, size⟩ := exists_subset_card_eq
    (show r ≤ #(univ : Finset (Fin q)) by simpa)
  have : Nonempty ↥A := ⟨⟨S, mem_powersetCard.mpr ⟨sub, size⟩⟩⟩
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥A ≤ Fintype.card (Fin n) by simpa [A] using hn)
  refine ⟨fun x => (Function.invFun e x).val, fun x =>
    (mem_powersetCard.mp (Function.invFun e x).property).2, ?_⟩
  intro T hT
  obtain ⟨x, hx⟩ := Function.invFun_surjective e.injective
    (⟨T, mem_powersetCard.mpr ⟨subset_univ _, hT⟩⟩ : ↥A)
  exact ⟨x, congrArg Subtype.val hx⟩

/-- Every edge avoids the sets at both endpoints. -/
lemma avoid (hq : q = 2 * r + 1) (f : Fin n → Finset (Fin q))
    (size : ∀ x, #(f x) = r) :
    ∃ c : Coloring n q, ∀ x y, c.color x y ∉ f x ∪ f y := by
  have fresh (S : Finset (Fin q)) (h : #S < q) : ∃ a, a ∉ S := by
    obtain ⟨a, _, ha⟩ := exists_mem_notMem_of_card_lt_card
      (show #S < #(univ : Finset (Fin q)) by simpa)
    exact ⟨a, ha⟩
  have bound (x y) : #(f x ∪ f y) < q := by
    have := card_union_le (f x) (f y)
    rw [size, size] at this
    omega
  let color (x y) := (fresh (f x ∪ f y) (bound x y)).choose
  have symm (x y) : color x y = color y x := by
    have same (S T : Finset (Fin q)) (hs : #S < q) (ht : #T < q) (eq : S = T) :
        (fresh S hs).choose = (fresh T ht).choose := by subst T; rfl
    exact same _ _ (bound x y) (bound y x) (union_comm _ _)
  exact ⟨⟨color, symm⟩, fun x y => (fresh _ (bound x y)).choose_spec⟩

lemma uses_all (hr : 0 < r) (hq : q = 2 * r + 1)
    {f : Fin n → Finset (Fin q)} (onto : ∀ S : Finset (Fin q), #S = r → ∃ x, f x = S)
    {c : Coloring n q} (avoidance : ∀ x y, c.color x y ∉ f x ∪ f y)
    (a : Fin q) : ∃ x y, x ≠ y ∧ c.color x y = a := by
  let other := ({a} : Finset (Fin q))ᶜ
  have ho : #other = 2 * r := by simp [other, card_compl, hq]
  obtain ⟨S, sub, size⟩ := exists_subset_card_eq (show r ≤ #other by omega)
  obtain ⟨x, hx⟩ := onto S size
  obtain ⟨y, hy⟩ := onto (other \ S) (by rw [card_sdiff_of_subset sub]; omega)
  refine ⟨x, y, ?_, ?_⟩
  · obtain ⟨b, hb⟩ := card_pos.mp (show 0 < #S by omega)
    rintro rfl
    have hb' : b ∈ other \ S := by rwa [← hy, hx]
    exact (mem_sdiff.mp hb').2 hb
  · have out := avoidance x y
    rw [hx, hy, union_sdiff_of_subset sub] at out
    simpa [other] using out

public theorem odd_palette (hr : 0 < r) (hq : q = 2 * r + 1)
    (hn : q.choose r ≤ n) [Nontrivial (Fin n)] :
    IsLeast {k | Guaranteed n q k} (r + 1) := by
  refine ⟨upper hq, ?_⟩
  intro k hk
  by_contra! small
  obtain ⟨f, size, onto⟩ := assign (by omega : r ≤ q) hn
  obtain ⟨c, avoids⟩ := avoid hq f size
  obtain ⟨S, hS, connected⟩ := hk c (uses_all hr hq onto avoids)
  obtain ⟨T, sub, hT⟩ := exists_superset_card_eq (show #S ≤ r by omega) (by simp; omega)
  obtain ⟨x, hx⟩ := onto T hT
  obtain ⟨y, adj⟩ := connected.preconnected.exists_adj_of_nontrivial x
  exact avoids x y (mem_union_left _ (hx.symm ▸ sub adj.2))

public theorem solution : IsLeast {k | Guaranteed 2024 13 k} 7 :=
  odd_palette (by decide : 0 < 6) (by decide) (by decide)

end Bariz.Turkey.GTST2024.P3
