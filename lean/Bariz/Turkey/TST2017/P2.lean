module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fintype.Card
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases

/-!
# Turkey Team Selection Test 2017, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1424403p8019044)

## Restatement

Some pairs of the $2017$ cities in a country are joined by direct two-way flights.
It is possible to travel from any city to any other, possibly with connections.
Find the least $k$ such that, for every such network, we can designate $k$ cities
as special so that each city, including each special city, has a direct flight to
a special city.

## Solution

**Answer.** $1344$.

Take a central city $O$ and attach $672$ paths $O,A_i,B_i,C_i$, with no other
flights. Each $C_i$ forces $B_i$ to be special, and $B_i$ requires at least one of
$A_i,C_i$ to be special. This gives the lower bound.

We prove by induction that for any tree on $n\ge3$ vertices, at most $2n/3$ special
vertices suffice. We may work with a spanning tree of the flight network, since
adding flights can only help.

Root the tree at any vertex. If every other vertex is adjacent to the root,
choose the root and one of its neighbours. Otherwise, take a vertex of greatest
depth and let $v$ be its grandparent. The subtree rooted at $v$ consists of $v$,
its children and its grandchildren. Choose $v$ and those of its children that have
children of their own. Every vertex of this subtree has a chosen neighbour.
If we chose $t$ children, the subtree contains at least $1+2t$ vertices.
Since $t\ge1$, we have $3(1+t)\le2(1+2t)$.

Remove the subtree. If at least three vertices remain, apply induction.
If just one remains, it is adjacent to $v$. If two remain, they are adjacent,
and choosing the parent of $v$ suffices. In all cases the proportion chosen is
at most $2/3$. Thus we need at most $\lfloor 2\cdot2017/3\rfloor=1344$ cities,
and we may add extra special cities if necessary. $\square$
-/

namespace Bariz.Turkey.TST2017.P2

open SimpleGraph Finset

variable {V : Type} {G : SimpleGraph V}

/-- Each city, even a special one, has a special neighbour. -/
@[expose] public def Covers (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ x, ∃ y ∈ S, G.Adj x y

@[expose] public def Guaranteed (n k : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Fintype.card V = n → G.Connected →
    ∃ S : Finset V, S.card = k ∧ Covers G S

/-- A spanning tree given by a choice of parent at each non-root vertex. -/
private structure Tree (G : SimpleGraph V) where
  root : V
  up : V → V
  edge : ∀ x, x ≠ root → G.Adj x (up x)
  level : ∀ x, x ≠ root → G.dist x root = G.dist (up x) root + 1

private lemma spanning (conn : G.Connected) : Nonempty (Tree G) := by
  obtain ⟨o⟩ := conn.nonempty
  have step (x : V) : ∃ y, x ≠ o → G.Adj x y ∧ G.dist x o = G.dist y o + 1 := by
    by_cases h : x = o
    · exact ⟨o, fun ne => (ne h).elim⟩
    obtain ⟨w, hw⟩ := conn.exists_walk_length_eq_dist x o
    cases w with
    | nil => exact (h rfl).elim
    | @cons _ y _ e w =>
      refine ⟨y, fun _ => ⟨e, ?_⟩⟩
      have a := conn.dist_triangle (u := x) (v := y) (w := o)
      rw [dist_eq_one_iff_adj.mpr e] at a
      rw [Walk.length_cons] at hw
      have b := dist_le w
      omega
  choose p hp using step
  exact ⟨⟨o, p, fun x h => (hp x h).1, fun x h => (hp x h).2⟩⟩

private def Tree.Closed (T : Tree G) (U : Finset V) : Prop :=
  ∀ x ∈ U, x ≠ T.root → T.up x ∈ U

private def Good (G : SimpleGraph V) (U S : Finset V) : Prop :=
  3 * S.card ≤ 2 * U.card ∧ ∀ x ∈ U, ∃ y ∈ S, G.Adj x y

private lemma Tree.root_mem (T : Tree G) {U : Finset V} (closed : T.Closed U)
    (hne : U.Nonempty) : T.root ∈ U := by
  obtain ⟨x, hx, least⟩ := U.exists_min_image (fun x => G.dist x T.root) hne
  by_cases h : x = T.root
  · exact h ▸ hx
  have := least (T.up x) (closed x hx h)
  have level := T.level x h
  omega

private lemma Tree.adj_two (T : Tree G) {U : Finset V} (closed : T.Closed U)
    (small : U.card ≤ 2) {x y : V} (hx : x ∈ U) (hy : y ∈ U) (ne : x ≠ y) :
    G.Adj x y := by
  classical
  have eq : U = {x, y} := by
    symm
    apply eq_of_subset_of_card_le
    · exact insert_subset hx (singleton_subset_iff.mpr hy)
    · simpa [ne] using small
  by_cases h : x = T.root
  · have h' : y ≠ T.root := h ▸ Ne.symm ne
    have e := T.edge y h'
    have a := closed y hy h'
    rw [eq, mem_insert, mem_singleton] at a
    rwa [a.resolve_right e.ne.symm, adj_comm] at e
  have e := T.edge x h
  have a := closed x hx h
  rw [eq, mem_insert, mem_singleton] at a
  rwa [a.resolve_left e.ne.symm] at e

/-- If one or two vertices remain, the previously selected vertex v
already covers its neighbour in the remainder. -/
private lemma Tree.short (T : Tree G) {R : Finset V} (closed : T.Closed R)
    (small : R.card ≤ 2) (v : V) (link : R.Nonempty → ∃ p ∈ R, G.Adj p v) :
    ∃ S : Finset V, 3 * S.card ≤ 2 * R.card ∧
      ∀ x ∈ R, G.Adj x v ∨ ∃ y ∈ S, G.Adj x y := by
  by_cases h : R.Nonempty
  · obtain ⟨p, hp, edge⟩ := link h
    by_cases ht : R.card = 2
    · refine ⟨{p}, by simp [ht], ?_⟩
      intro x hx
      by_cases e : x = p
      · exact .inl (e.symm ▸ edge)
      · exact .inr ⟨p, mem_singleton_self _, T.adj_two closed small hx hp e⟩
    · have pos := card_pos.mpr h
      obtain ⟨q, rfl⟩ := card_eq_one.mp (show R.card = 1 by omega)
      rw [mem_singleton] at hp
      refine ⟨∅, by simp, ?_⟩
      intro x hx
      rw [mem_singleton] at hx
      exact .inl ((hx.trans hp.symm).symm ▸ edge)
  · exact ⟨∅, by simp, fun x hx => (h ⟨x, hx⟩).elim⟩

/-- Cut off the branch rooted at the grandparent v of a deepest vertex w. -/
private lemma Tree.prune [DecidableEq V] (T : Tree G) (U : Finset V)
    (closed : T.Closed U) (w : V) (hw : w ∈ U)
    (far : 2 ≤ G.dist w T.root) (deepest : ∀ x ∈ U, G.dist x T.root ≤ G.dist w T.root) :
    ∃ (D S : Finset V) (v : V), D ⊆ U ∧ v ∈ D ∧ v ∈ S ∧ Good G D S ∧
      T.Closed (U \ D) ∧ ((U \ D).Nonempty → ∃ p ∈ U \ D, G.Adj p v) := by
  let d (x : V) := G.dist x T.root
  let u := T.up w
  let v := T.up u
  have wn : w ≠ T.root := by intro e; simp [e] at far
  have uw : d w = d u + 1 := T.level w wn
  have un : u ≠ T.root := by
    intro e
    change 2 ≤ d w at far
    have zero : d u = 0 := by simp [d, e]
    omega
  have vu : d u = d v + 1 := T.level u un
  have hu : u ∈ U := closed w hw wn
  have hv : v ∈ U := closed u hu un
  let A := U.filter fun x => x ≠ T.root ∧ T.up x = v
  let B := U.filter fun x => x ≠ T.root ∧ T.up x ∈ A
  let D := insert v (A ∪ B)
  let C := B.image T.up
  let S := insert v C
  have ua : u ∈ A := mem_filter.mpr ⟨hu, un, rfl⟩
  have wb : w ∈ B := mem_filter.mpr ⟨hw, wn, ua⟩
  have sub : D ⊆ U :=
    insert_subset hv (union_subset (filter_subset _ _) (filter_subset _ _))
  have da (x : V) (hx : x ∈ A) : d x = d v + 1 := by
    obtain ⟨_, h, e⟩ := mem_filter.mp hx
    simpa only [d, e] using T.level x h
  have db (x : V) (hx : x ∈ B) : d x = d v + 2 := by
    obtain ⟨_, h, e⟩ := mem_filter.mp hx
    exact (T.level x h).trans (congrArg (· + 1) (da _ e))
  have card : D.card = A.card + B.card + 1 := by
    have dis : Disjoint A B := by
      apply Finset.disjoint_left.mpr
      intro x ha hb
      have ah := da x ha
      have := db x hb
      omega
    have nd : v ∉ A ∪ B := by
      intro e
      rcases mem_union.mp e with h | h
      · have := da v h
        omega
      · have := db v h
        omega
    unfold D
    rw [card_insert_of_notMem nd, card_union_of_disjoint dis]
  have ca : C ⊆ A := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hy).2.2
  have uc : u ∈ C := mem_image_of_mem T.up wb
  have cost : 3 * S.card ≤ 2 * D.card := by
    have a := card_le_card ca
    have b : C.card ≤ B.card := card_image_le
    have pos : 0 < C.card := card_pos.mpr ⟨u, uc⟩
    have h : S.card ≤ C.card + 1 := card_insert_le v C
    omega
  have vd : v ∈ D := mem_insert_self _ _
  have vs : v ∈ S := mem_insert_self _ _
  have closed' : T.Closed (U \ D) := by
    intro x hx h
    obtain ⟨inU, out⟩ := mem_sdiff.mp hx
    refine mem_sdiff.mpr ⟨closed x inU h, ?_⟩
    intro e
    rcases mem_insert.mp e with eq | rest
    · exact out (mem_insert_of_mem (mem_union_left _ (mem_filter.mpr ⟨inU, h, eq⟩)))
    rcases mem_union.mp rest with ha | hb
    · exact out (mem_insert_of_mem (mem_union_right _ (mem_filter.mpr ⟨inU, h, ha⟩)))
    have bound : d x ≤ d w := deepest x inU
    have depth : d x = d (T.up x) + 1 := T.level x h
    have := db _ hb
    omega
  refine ⟨D, S, v, sub, vd, vs, ⟨cost, ?_⟩, closed', ?_⟩
  · intro x hx
    rcases mem_insert.mp hx with e | e
    · subst x
      exact ⟨u, mem_insert_of_mem uc, (T.edge u un).symm⟩
    rcases mem_union.mp e with ha | hb
    · obtain ⟨_, h, eq⟩ := mem_filter.mp ha
      exact ⟨v, vs, eq ▸ T.edge x h⟩
    · exact ⟨T.up x, mem_insert_of_mem (mem_image_of_mem T.up hb),
        T.edge x (mem_filter.mp hb).2.1⟩
  · intro nonempty
    have hn := T.root_mem closed' nonempty
    have vn : v ≠ T.root := fun e => (mem_sdiff.mp hn).2 (e ▸ vd)
    refine ⟨T.up v, mem_sdiff.mpr ⟨closed v hv vn, ?_⟩, (T.edge v vn).symm⟩
    have step : d v = d (T.up v) + 1 := T.level v vn
    intro e
    rcases mem_insert.mp e with eq | rest
    · exact (T.edge v vn).ne eq.symm
    rcases mem_union.mp rest with h | h
    · have := da _ h
      omega
    · have := db _ h
      omega

private lemma Tree.select (T : Tree G) (U : Finset V) (closed : T.Closed U)
    (large : 3 ≤ U.card) : ∃ S : Finset V, Good G U S := by
  classical
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    have ne := card_pos.mp (show 0 < U.card by omega)
    obtain ⟨w, hw, deep⟩ := U.exists_max_image (fun x => G.dist x T.root) ne
    by_cases far : 2 ≤ G.dist w T.root
    · obtain ⟨D, S, v, sub, vd, vs, good, keep, link⟩ := T.prune U closed w hw far deep
      let R := U \ D
      have rest : ∃ W : Finset V, 3 * W.card ≤ 2 * R.card ∧
          ∀ x ∈ R, G.Adj x v ∨ ∃ y ∈ W, G.Adj x y := by
        by_cases big : 3 ≤ R.card
        · have proper : R ⊂ U := (ssubset_iff_of_subset sdiff_subset).mpr
            ⟨v, sub vd, fun h => (mem_sdiff.mp h).2 vd⟩
          obtain ⟨W, cost, cover⟩ := ih R proper keep big
          exact ⟨W, cost, fun x hx => Or.inr (cover x hx)⟩
        · exact T.short (R := R) keep (by omega) v link
      obtain ⟨W, cost, more⟩ := rest
      refine ⟨S ∪ W, ?_, ?_⟩
      · have total : R.card + D.card = U.card := card_sdiff_add_card_eq_card sub
        have := card_union_le S W
        have bound := good.1
        omega
      · intro x hx
        by_cases e : x ∈ D
        · obtain ⟨y, hy, edge⟩ := good.2 x e
          exact ⟨y, mem_union_left _ hy, edge⟩
        rcases more x (mem_sdiff.mpr ⟨hx, e⟩) with h | ⟨y, hy, edge⟩
        · exact ⟨v, mem_union_left _ vs, h⟩
        · exact ⟨y, mem_union_right _ hy, edge⟩
    · have leaf (x : V) (hx : x ∈ U) (h : x ≠ T.root) : G.Adj x T.root := by
        have d := deep x hx
        have l := T.level x h
        exact dist_eq_one_iff_adj.mp (by omega)
      have other : ∃ x ∈ U, x ≠ T.root := by
        by_contra! h
        have sub : U ⊆ {T.root} := fun x hx => mem_singleton.mpr (h x hx)
        have := card_le_card sub
        rw [card_singleton] at this
        omega
      obtain ⟨x, hx, xn⟩ := other
      refine ⟨{x, T.root}, ?_, ?_⟩
      · rw [card_pair xn]
        omega
      · intro y hy
        by_cases e : y = T.root
        · exact ⟨x, mem_insert_self _ _, e.symm ▸ (leaf x hx xn).symm⟩
        exact ⟨T.root, by simp, leaf y hy e⟩

/-- Every connected network of order at least three has a total dominating set
of size at most two thirds of its order. -/
public theorem upper [Fintype V] (conn : G.Connected) (large : 3 ≤ Fintype.card V) :
    ∃ S : Finset V, 3 * S.card ≤ 2 * Fintype.card V ∧ Covers G S := by
  obtain ⟨T⟩ := spanning conn
  obtain ⟨S, hs, cover⟩ := T.select univ (fun _ _ _ => mem_univ _) (by simpa using large)
  exact ⟨S, by simpa using hs, fun x => cover x (mem_univ _)⟩

/-- A hub with m disjoint arms of length three. -/
private abbrev City (m : ℕ) := Option (Fin m × Fin 3)

private def arms (m : ℕ) : SimpleGraph (City m) :=
  fromRel fun x y => ∃ i : Fin m, (x = none ∧ y = some (i, 0)) ∨
    (x = some (i, 0) ∧ y = some (i, 1)) ∨ (x = some (i, 1) ∧ y = some (i, 2))

private lemma connected_arms (m : ℕ) : (arms m).Connected := by
  apply (connected_iff_exists_forall_reachable _).mpr
  refine ⟨none, ?_⟩
  rintro (_ | ⟨i, j⟩)
  · exact Reachable.refl _
  have a : (arms m).Adj none (some (i, 0)) := by
    rw [arms, fromRel_adj]
    exact ⟨by simp, .inl ⟨i, .inl ⟨rfl, rfl⟩⟩⟩
  have b : (arms m).Adj (some (i, 0)) (some (i, 1)) := by
    rw [arms, fromRel_adj]
    exact ⟨by simp, .inl ⟨i, .inr (.inl ⟨rfl, rfl⟩)⟩⟩
  have c : (arms m).Adj (some (i, 1)) (some (i, 2)) := by
    rw [arms, fromRel_adj]
    exact ⟨by simp, .inl ⟨i, .inr (.inr ⟨rfl, rfl⟩)⟩⟩
  have ab := a.reachable.trans b.reachable
  fin_cases j
  · exact a.reachable
  · exact ab
  · exact ab.trans c.reachable

private lemma lower {m : ℕ} (S : Finset (City m)) (cover : Covers (arms m) S) :
    m * 2 ≤ S.card := by
  have middle (i : Fin m) : some (i, (1 : Fin 3)) ∈ S := by
    obtain ⟨y, hy, h⟩ := cover (some (i, 2))
    simp [arms, fromRel_adj] at h
    grind
  have endpt (i : Fin m) : ∃ j : Fin 3, j ≠ 1 ∧ some (i, j) ∈ S := by
    obtain ⟨y, hy, h⟩ := cover (some (i, 1))
    simp [arms, fromRel_adj] at h
    have e : y = some (i, 0) ∨ y = some (i, 2) := by grind
    rcases e with rfl | rfl
    · exact ⟨0, by decide, hy⟩
    · exact ⟨2, by decide, hy⟩
  choose j hj hmem using endpt
  let f : Fin m × Bool → City m := fun p => some (p.1, if p.2 then j p.1 else 1)
  have inj : Function.Injective f := by
    rintro ⟨i, a⟩ ⟨k, b⟩ h
    simp only [f, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, e⟩ := h
    cases a <;> cases b <;> simp_all [Ne.symm (hj _)]
  have sub : Set.MapsTo f ↑(univ : Finset (Fin m × Bool)) ↑S := by
    rintro ⟨i, b⟩ _
    cases b
    · exact middle i
    · exact hmem i
  simpa using card_le_card_of_injOn f sub inj.injOn

public theorem solution : Guaranteed 2017 1344 ∧ ∀ k, Guaranteed 2017 k → 1344 ≤ k := by
  constructor
  · intro V _ G size conn
    obtain ⟨S, bound, cover⟩ := upper conn (by omega)
    obtain ⟨W, sub, hw⟩ := exists_superset_card_eq (s := S) (n := 1344) (by omega) (by omega)
    refine ⟨W, hw, ?_⟩
    intro x
    obtain ⟨y, hy, edge⟩ := cover x
    exact ⟨y, sub hy, edge⟩
  · intro k hk
    have size : Fintype.card (City 672) = 2017 := by simp [City]
    obtain ⟨S, rfl, cover⟩ := hk _ (arms 672) size (connected_arms 672)
    exact lower S cover

end Bariz.Turkey.TST2017.P2
