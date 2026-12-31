module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Range

/-!
# Turkey JBMO Team Selection Test 2016, Problem 8

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1246275p6394059)

## Restatement

A connected simple graph has $2016$ vertices and $k$ edges. Find the largest
possible $k$ for which, in every such graph, one can delete a set of pairwise
nonadjacent vertices, together with their incident edges, and leave a
disconnected graph.

## Solution

**Answer.** $4028$. We prove that the answer for $n\ge 3$ vertices is $2n-4$.

Join two adjacent vertices to all the others. This takes $2n-3$ edges.
Even if we add any number of further edges, at least one of these two
vertices survives every allowed deletion, keeping the graph connected.
The count $2n-4$ is attainable too. Deleting one edge incident to just one
of the two chosen vertices leaves the other adjacent to every vertex.

For the converse, suppose no allowed deletion disconnects the graph.
Fix a vertex $r$, let $S$ consist of the other vertices and let $D$ be the
set of neighbours of $r$. Then $S$ induces a connected graph. Also, for
every nonempty $Y\subseteq S\setminus D$, the vertices of $S\setminus Y$
adjacent to $Y$ include two adjacent vertices. Otherwise we could delete
all these neighbours and separate $Y$ from $r$.

We claim that whenever $D\subseteq S$ satisfy these two conditions,
$$ e(S)+|D|\ge 2|S|-1, $$
where $e(S)$ counts the edges inside $S$. This will do, since our original
graph has exactly $e(S)+|D|$ edges and $|S|=n-1$.

We induct on $|S|$. If $D$ has no adjacent pair, taking $Y=S\setminus D$
shows that $S=D$. By connectivity, $S$ then has at most one vertex, as
required. Otherwise take adjacent vertices $v,w\in D$.

If $S\setminus\{v\}$ is connected, remove $v$ from both sets and add all
its neighbours in $S$ to the new $D$. The second condition still holds,
since the sets $Y$ to be considered have no neighbour at $v$. If $v$ had
$d$ neighbours in $S$, we lose $d$ edges and one member of $D$, and add
at most $d-1$ new members, since $w$ was already there. Thus the left
side drops by at least two, and induction proves the claim.

Otherwise partition $S\setminus\{v\}$ into two nonempty parts with no
edges between them. Adjoin $v$ to each, obtaining $A$ and $B$. Each
induces a connected graph, since the only way out of either part is through
$v$. Each also satisfies the second condition with $D$ restricted to that
part, since $v\in D$ and no eligible $Y$ has a neighbour outside its part.
Adding the two induction bounds counts every edge once and $v$ twice in
$D$. As $|A|+|B|=|S|+1$, this gives exactly the desired inequality. $\square$

## Formalization

The vertices are numbered from $0$ to $n-1$. An edge is counted by listing its
smaller endpoint first. Connectivity means that every partition into two
nonempty parts has an edge across it. We require that the given number of
edges actually occurs in a connected graph.
-/

namespace Bariz.Turkey.JTST2016.P8

open Finset

@[expose] public def Simple (E : ℕ → ℕ → Prop) : Prop :=
  (∀ x, ¬E x x) ∧ ∀ x y, E x y → E y x

open Classical in
@[expose] public noncomputable def edges (E : ℕ → ℕ → Prop) (S : Finset ℕ) :=
  (S ×ˢ S).filter fun p => p.1 < p.2 ∧ E p.1 p.2

@[expose] public def Connected (E : ℕ → ℕ → Prop) (S : Finset ℕ) : Prop :=
  ∀ Y ⊆ S, Y.Nonempty → ∀ v ∈ S, v ∉ Y → ∃ x ∈ Y, ∃ y ∈ S, y ∉ Y ∧ E x y

@[expose] public def Cut (E : ℕ → ℕ → Prop) (S : Finset ℕ) : Prop :=
  ∃ I ⊆ S, (∀ x ∈ I, ∀ y ∈ I, ¬E x y) ∧ ¬Connected E (S \ I)

@[expose] public def Good (n k : ℕ) : Prop :=
  (∃ E, Simple E ∧ Connected E (range n) ∧ (edges E (range n)).card = k) ∧
  ∀ E, Simple E → Connected E (range n) → (edges E (range n)).card = k → Cut E (range n)

variable {E : ℕ → ℕ → Prop} {S A B D D' : Finset ℕ} {v : ℕ}

private lemma edge_iff {x y : ℕ} :
    (x, y) ∈ edges E S ↔ x ∈ S ∧ y ∈ S ∧ x < y ∧ E x y := by
  simp [edges, and_assoc]

open Classical in
private noncomputable def neighbours (E : ℕ → ℕ → Prop) (S : Finset ℕ) (v : ℕ) :=
  S.filter (E v)

/-- Count the edges lost on deleting a vertex. -/
private lemma erase_count (g : Simple E) (hv : v ∈ S) :
    (edges E S).card = (edges E (S.erase v)).card + (neighbours E S v).card := by
  classical
  let f (x : ℕ) := (min v x, max v x)
  have inj : Function.Injective f := by
    intro x y eq
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj eq
    omega
  have union : edges E S =
      edges E (S.erase v) ∪ (neighbours E S v).image f := by
    ext ⟨x, y⟩
    rw [edge_iff, mem_union, edge_iff, mem_erase, mem_erase, mem_image]
    constructor
    · rintro ⟨hx, hy, lt, e⟩
      by_cases h : x = v
      · subst x
        exact Or.inr ⟨y, mem_filter.mpr ⟨hy, e⟩,
          by simp [f, min_eq_left lt.le, max_eq_right lt.le]⟩
      by_cases k : y = v
      · subst y
        exact Or.inr ⟨x, mem_filter.mpr ⟨hx, g.2 _ _ e⟩,
          by simp [f, min_eq_right lt.le, max_eq_left lt.le]⟩
      exact Or.inl ⟨⟨h, hx⟩, ⟨k, hy⟩, lt, e⟩
    · rintro (⟨⟨_, hx⟩, ⟨_, hy⟩, lt, e⟩ | ⟨z, hz, he⟩)
      · exact ⟨hx, hy, lt, e⟩
      obtain ⟨hz₀, e⟩ := mem_filter.mp hz
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
      rcases lt_trichotomy v z with h | rfl | h
      · obtain rfl : x = v := by omega
        obtain rfl : y = z := by omega
        exact ⟨hv, hz₀, h, e⟩
      · exact (g.1 _ e).elim
      · obtain rfl : x = z := by omega
        obtain rfl : y = v := by omega
        exact ⟨hz₀, hv, h, g.2 _ _ e⟩
  rw [union, card_union_of_disjoint, card_image_of_injective _ inj]
  apply disjoint_left.mpr
  rintro ⟨x, y⟩ h₁ h₂
  obtain ⟨hx, hy, _⟩ := edge_iff.mp h₁
  obtain ⟨z, _, he⟩ := mem_image.mp h₂
  obtain ⟨a, b⟩ := Prod.mk.inj he
  rw [mem_erase] at hx hy
  omega

/-- To test connectivity it suffices to separate a fixed vertex from a nonempty set. -/
private lemma from_root (g : Simple E) (v : ℕ)
    (root : ∀ Y ⊆ S, Y.Nonempty → v ∉ Y → ∃ x ∈ Y, ∃ y ∈ S, y ∉ Y ∧ E x y) :
    Connected E S := by
  intro Y sub ne u hu out
  by_cases h : v ∈ Y
  · obtain ⟨x, hx, y, hy, no, e⟩ := root (S \ Y) sdiff_subset
      ⟨u, mem_sdiff.mpr ⟨hu, out⟩⟩ (by simp [h])
    have : y ∈ Y := by by_contra hn; exact no (mem_sdiff.mpr ⟨hy, hn⟩)
    exact ⟨y, this, x, (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2, g.2 _ _ e⟩
  · exact root Y sub ne h

private def Boundary (E : ℕ → ℕ → Prop) (S D : Finset ℕ) : Prop :=
  ∀ Y ⊆ S, Y.Nonempty → Disjoint Y D →
    ∃ x ∈ S, ∃ y ∈ S, E x y ∧ x ∉ Y ∧ y ∉ Y ∧
      (∃ u ∈ Y, E u x) ∧ (∃ w ∈ Y, E w y)

private lemma restrict_boundary (b : Boundary E S D) (sub : A ⊆ S)
    (closed : ∀ x ∈ A, x ∉ D' → x ∉ D ∧ ∀ y ∈ S, E x y → y ∈ A) :
    Boundary E A D' := by
  intro Y sy ne dis
  have cl (x) (hx : x ∈ Y) := closed x (sy hx) (disjoint_left.mp dis hx)
  obtain ⟨x, hx, y, hy, e, ox, oy, ⟨u, hu, eu⟩, ⟨w, hw, ew⟩⟩ :=
    b Y (sy.trans sub) ne (disjoint_left.mpr fun x hx => (cl x hx).1)
  exact ⟨x, (cl u hu).2 x hx eu, y, (cl w hw).2 y hy ew, e, ox, oy,
    ⟨u, hu, eu⟩, ⟨w, hw, ew⟩⟩

private structure Piece (E : ℕ → ℕ → Prop) (S : Finset ℕ) (v : ℕ) (A : Finset ℕ) :
    Prop where
  smaller : A ⊂ S
  root : v ∈ A
  closed : ∀ x ∈ A, x ≠ v → ∀ y ∈ S, E x y → y ∈ A

private lemma split_at (g : Simple E) (hv : v ∈ S) (disc : ¬Connected E (S.erase v)) :
    ∃ A B, Piece E S v A ∧ Piece E S v B ∧ A ∪ B = S ∧ A ∩ B = {v} := by
  simp only [Connected, not_forall, not_exists, not_and] at disc
  obtain ⟨X, sub, ⟨x, hx⟩, y, hy, oy, sep⟩ := disc
  let Y := S.erase v \ X
  have sy : Y ⊆ S.erase v := sdiff_subset
  have inY : y ∈ Y := mem_sdiff.mpr ⟨hy, oy⟩
  have sX : insert v X ⊆ S := insert_subset hv (sub.trans (erase_subset _ _))
  have sY : insert v Y ⊆ S := insert_subset hv (sy.trans (erase_subset _ _))
  refine ⟨insert v X, insert v Y, ⟨?_, mem_insert_self .., ?_⟩,
    ⟨?_, mem_insert_self .., ?_⟩, ?_, ?_⟩
  · exact (ssubset_iff_of_subset sX).mpr
      ⟨y, (mem_erase.mp hy).2, by simp [(mem_erase.mp hy).1, oy]⟩
  · intro a ha na b hb e
    have ax := (mem_insert.mp ha).resolve_left na
    by_cases h : b = v
    · exact mem_insert.mpr (.inl h)
    by_contra out
    exact sep a ax b (mem_erase.mpr ⟨h, hb⟩) (fun h => out (mem_insert_of_mem h)) e
  · have nx := (mem_erase.mp (sub hx)).1
    exact (ssubset_iff_of_subset sY).mpr
      ⟨x, (mem_erase.mp (sub hx)).2, by simp [nx, Y, hx]⟩
  · intro a ha na b hb e
    obtain ⟨ahs, out⟩ := mem_sdiff.mp ((mem_insert.mp ha).resolve_left na)
    by_cases h : b = v
    · exact mem_insert.mpr (.inl h)
    exact mem_insert_of_mem (mem_sdiff.mpr ⟨mem_erase.mpr ⟨h, hb⟩,
      fun bx => sep b bx a ahs out (g.2 _ _ e)⟩)
  · apply Subset.antisymm (union_subset sX sY)
    intro a ha
    simp only [Y, mem_union, mem_insert, mem_sdiff, mem_erase]
    grind
  · ext a
    simp only [Y, mem_inter, mem_insert, mem_sdiff, mem_singleton]
    grind

private lemma Piece.connected (p : Piece E S v A) (g : Simple E) (c : Connected E S) :
    Connected E A := by
  apply from_root g v
  intro Y sub ne out
  obtain ⟨x, hx, y, hy, no, e⟩ :=
    c Y (sub.trans p.smaller.1) ne v (p.smaller.1 p.root) out
  have nx : x ≠ v := by rintro rfl; contradiction
  exact ⟨x, hx, y, p.closed x (sub hx) nx y hy e, no, e⟩

private lemma Piece.boundary (p : Piece E S v A) (b : Boundary E S D) (hv : v ∈ D) :
    Boundary E A (A ∩ D) := by
  apply restrict_boundary b p.smaller.1
  intro x hx out
  have ox : x ∉ D := fun h => out (mem_inter.mpr ⟨hx, h⟩)
  exact ⟨ox, p.closed x hx (by rintro rfl; contradiction)⟩

private lemma piece_count (g : Simple E) (a : Piece E S v A) (b : Piece E S v B)
    (cover : A ∪ B = S) (meet : A ∩ B = {v}) :
    (edges E S).card = (edges E A).card + (edges E B).card := by
  have union : edges E S = edges E A ∪ edges E B := by
    ext ⟨x, y⟩
    rw [mem_union, edge_iff, edge_iff, edge_iff]
    constructor
    · rintro ⟨hx, hy, lt, e⟩
      have cases_x := mem_union.mp (show x ∈ A ∪ B by rwa [cover])
      have cases_y := mem_union.mp (show y ∈ A ∪ B by rwa [cover])
      by_cases eq : x = v
      · subst x
        exact cases_y.imp (fun ha => ⟨a.root, ha, lt, e⟩) (fun hb => ⟨b.root, hb, lt, e⟩)
      exact cases_x.imp (fun ha => ⟨ha, a.closed _ ha eq _ hy e, lt, e⟩)
        (fun hb => ⟨hb, b.closed _ hb eq _ hy e, lt, e⟩)
    · rintro (⟨hx, hy, lt, e⟩ | ⟨hx, hy, lt, e⟩)
      · exact ⟨a.smaller.1 hx, a.smaller.1 hy, lt, e⟩
      · exact ⟨b.smaller.1 hx, b.smaller.1 hy, lt, e⟩
  rw [union, card_union_of_disjoint]
  apply disjoint_left.mpr
  rintro ⟨x, y⟩ hx hy
  obtain ⟨ax, ay, _, e⟩ := edge_iff.mp hx
  obtain ⟨bx, by', _⟩ := edge_iff.mp hy
  have eq (z) (ha : z ∈ A) (hb : z ∈ B) : z = v := by
    exact mem_singleton.mp (meet ▸ mem_inter.mpr ⟨ha, hb⟩ : z ∈ ({v} : Finset ℕ))
  rw [eq _ ax bx, eq _ ay by'] at e
  exact g.1 _ e

/-- If the distinguished vertices are independent, there can be at most one vertex. -/
private lemma no_pair (c : Connected E S) (b : Boundary E S D)
    (indep : ∀ x ∈ D, ∀ y ∈ D, ¬E x y) :
    2 * S.card ≤ (edges E S).card + D.card + 1 := by
  have sub : S ⊆ D := by
    intro u hu
    by_contra out
    obtain ⟨x, hx, y, hy, e, ox, oy, _⟩ :=
      b (S \ D) sdiff_subset ⟨u, mem_sdiff.mpr ⟨hu, out⟩⟩ sdiff_disjoint
    have dx : x ∈ D := by by_contra h; exact ox (mem_sdiff.mpr ⟨hx, h⟩)
    have dy : y ∈ D := by by_contra h; exact oy (mem_sdiff.mpr ⟨hy, h⟩)
    exact indep x dx y dy e
  have small : S.card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    by_contra ne
    obtain ⟨a, ha, z, hz, _, e⟩ :=
      c {x} (singleton_subset_iff.mpr hx) (singleton_nonempty _) y hy (by simp [Ne.symm ne])
    exact indep a (sub ((singleton_subset_iff.mpr hx) ha)) z (sub hz) e
  have := card_le_card sub
  omega

/-- Delete one of two adjacent distinguished vertices and mark all its neighbours. -/
private lemma transfer (g : Simple E) (sub : D ⊆ S) (b : Boundary E S D)
    (dv : v ∈ D) {w : ℕ} (dw : w ∈ D) (e : E v w) :
    ∃ D' ⊆ S.erase v, Boundary E (S.erase v) D' ∧
      (edges E (S.erase v)).card + D'.card + 2 ≤ (edges E S).card + D.card := by
  classical
  let N := neighbours E S v
  have mem (x) : x ∈ N ↔ x ∈ S ∧ E v x := mem_filter
  have ne (x) (h : E v x) : x ≠ v := by rintro rfl; exact g.1 _ h
  refine ⟨D.erase v ∪ N, ?_, ?_, ?_⟩
  · apply union_subset
    · exact erase_subset_erase _ sub
    · intro x hx
      obtain ⟨hs, ex⟩ := (mem x).mp hx
      exact mem_erase.mpr ⟨ne x ex, hs⟩
  · apply restrict_boundary b (erase_subset _ _)
    intro x hx out
    obtain ⟨nx, hs⟩ := mem_erase.mp hx
    refine ⟨fun hd => out (mem_union_left _ (mem_erase.mpr ⟨nx, hd⟩)), ?_⟩
    intro y hy ex
    refine mem_erase.mpr ⟨?_, hy⟩
    rintro rfl
    exact out (mem_union_right _ ((mem x).mpr ⟨hs, g.2 _ _ ex⟩))
  · have pos : 0 < (D.erase v ∩ N).card := card_pos.mpr
      ⟨w, mem_inter.mpr ⟨mem_erase.mpr ⟨ne w e, dw⟩, (mem w).mpr ⟨sub dw, e⟩⟩⟩
    have := card_union_add_card_inter (D.erase v) N
    have := card_erase_add_one dv
    rw [erase_count g (sub dv)]
    change _ ≤ (edges E (S.erase v)).card + N.card + D.card
    omega

private lemma count (g : Simple E) (sub : D ⊆ S) (c : Connected E S) (b : Boundary E S D) :
    2 * S.card ≤ (edges E S).card + D.card + 1 := by
  induction S using Finset.strongInductionOn generalizing D with
  | _ S ih =>
    by_cases pair : ∃ v ∈ D, ∃ w ∈ D, E v w
    · obtain ⟨v, dv, w, dw, e⟩ := pair
      have hv := sub dv
      by_cases connected : Connected E (S.erase v)
      · obtain ⟨D', sd, bd, cost⟩ := transfer g sub b dv dw e
        have bound := ih (S.erase v) (erase_ssubset hv) sd connected bd
        have := card_erase_add_one hv
        omega
      · obtain ⟨A, B, pa, pb, cover, meet⟩ := split_at g hv connected
        have left := ih A pa.smaller inter_subset_left (pa.connected g c) (pa.boundary b dv)
        have right := ih B pb.smaller inter_subset_left (pb.connected g c) (pb.boundary b dv)
        have vertices := card_union_add_card_inter A B
        rw [cover, meet, card_singleton] at vertices
        have marks := card_union_add_card_inter (A ∩ D) (B ∩ D)
        have union : A ∩ D ∪ B ∩ D = D := by
          rw [← union_inter_distrib_right, cover, inter_eq_right.mpr sub]
        have inter : (A ∩ D) ∩ (B ∩ D) = {v} := by
          rw [← meet]
          ext x
          have h : x ∈ A ∩ B → x ∈ D := by
            rw [meet, mem_singleton]
            rintro rfl
            exact dv
          simp only [mem_inter] at h ⊢
          grind
        rw [union, inter, card_singleton] at marks
        rw [piece_count g pa pb cover meet]
        omega
    · apply no_pair c b
      exact fun x hx y hy e => pair ⟨x, hx, y, hy, e⟩

private lemma lower (g : Simple E) (hv : v ∈ S) (safe : ¬Cut E S) :
    2 * S.card ≤ (edges E S).card + 3 := by
  classical
  have connected (I) (sub : I ⊆ S) (indep : ∀ x ∈ I, ∀ y ∈ I, ¬E x y) :
      Connected E (S \ I) := by
    by_contra h
    exact safe ⟨I, sub, indep, h⟩
  have conn : Connected E (S.erase v) := by
    rw [← sdiff_singleton_eq_erase]
    apply connected _ (singleton_subset_iff.mpr hv)
    simp [g.1]
  let D := neighbours E S v
  have mem (x) : x ∈ D ↔ x ∈ S ∧ E v x := mem_filter
  have sub : D ⊆ S.erase v := by
    intro x hx
    obtain ⟨hs, e⟩ := (mem x).mp hx
    exact mem_erase.mpr ⟨by rintro rfl; exact g.1 _ e, hs⟩
  have boundary : Boundary E (S.erase v) D := by
    intro Y sy ne dis
    let I := (S.erase v).filter fun x => x ∉ Y ∧ ∃ u ∈ Y, E u x
    have inside : I ⊆ S.erase v := filter_subset _ _
    have adjacent : ∃ x ∈ I, ∃ y ∈ I, E x y := by
      by_contra h
      have c := connected I (inside.trans (erase_subset _ _))
        (fun x hx y hy e => h ⟨x, hx, y, hy, e⟩)
      have ysub : Y ⊆ S \ I := by
        intro x hx
        exact mem_sdiff.mpr ⟨(mem_erase.mp (sy hx)).2, fun hi => (mem_filter.mp hi).2.1 hx⟩
      have rv : v ∈ S \ I := mem_sdiff.mpr ⟨hv, fun h => notMem_erase _ _ (inside h)⟩
      obtain ⟨x, hx, y, hy, out, e⟩ := c Y ysub ne v rv (fun h => notMem_erase _ _ (sy h))
      have ny : y ≠ v := by
        rintro rfl
        exact disjoint_left.mp dis hx ((mem x).mpr ⟨(mem_erase.mp (sy hx)).2, g.2 _ _ e⟩)
      obtain ⟨hs, hi⟩ := mem_sdiff.mp hy
      exact hi (mem_filter.mpr ⟨mem_erase.mpr ⟨ny, hs⟩, out, x, hx, e⟩)
    obtain ⟨x, hx, y, hy, e⟩ := adjacent
    obtain ⟨xs, ox, ex⟩ := mem_filter.mp hx
    obtain ⟨ys, oy, ey⟩ := mem_filter.mp hy
    exact ⟨x, xs, y, ys, e, ox, oy, ex, ey⟩
  have bound := count g sub conn boundary
  have := card_erase_add_one hv
  rw [erase_count g hv]
  change _ ≤ (edges E (S.erase v)).card + D.card + 3
  omega

private def Hub (E : ℕ → ℕ → Prop) (S : Finset ℕ) (v : ℕ) : Prop :=
  ∀ x ∈ S, x ≠ v → E v x

private lemma hub_connected (g : Simple E) (hub : Hub E S v) (hv : v ∈ A) (sub : A ⊆ S) :
    Connected E A := by
  apply from_root g v
  rintro Y sy ⟨x, hx⟩ out
  have nx : x ≠ v := by rintro rfl; contradiction
  exact ⟨x, hx, v, hv, out, g.2 _ _ (hub x (sub (sy hx)) nx)⟩

private lemma two_hubs (g : Simple E) (h₀ : Hub E S 0) (h₁ : Hub E S 1)
    (z : 0 ∈ S) (o : 1 ∈ S) : ¬Cut E S := by
  rintro ⟨I, _, indep, disc⟩
  by_cases h : 0 ∈ I
  · have no : 1 ∉ I := fun hi => indep 0 h 1 hi (h₀ _ o (by decide))
    exact disc (hub_connected g h₁ (mem_sdiff.mpr ⟨o, no⟩) sdiff_subset)
  · exact disc (hub_connected g h₀ (mem_sdiff.mpr ⟨z, h⟩) sdiff_subset)

private lemma hub_count (g : Simple E) (hub : Hub E S v) (hv : v ∈ S) :
    (edges E S).card = (edges E (S.erase v)).card + (S.erase v).card := by
  classical
  rw [erase_count g hv]
  have eq : neighbours E S v = S.erase v := by
    ext x
    rw [neighbours, mem_filter, mem_erase]
    exact ⟨fun ⟨hx, e⟩ => ⟨by rintro rfl; exact g.1 _ e, hx⟩, fun ⟨h, hx⟩ => ⟨hx, hub x hx h⟩⟩
  rw [eq]

/-- Start with some required edges and add arbitrary available edges up to the given count. -/
private lemma complete_to {F : ℕ → ℕ → Prop} {k : ℕ} (g : Simple E)
    (sub : edges E S ⊆ edges F S) (le : (edges E S).card ≤ k) (ge : k ≤ (edges F S).card) :
    ∃ T, Simple T ∧ (edges T S).card = k ∧ ∀ x ∈ S, ∀ y ∈ S, E x y → T x y := by
  obtain ⟨W, inc, allowed, size⟩ := exists_subsuperset_card_eq sub le ge
  let T (x y : ℕ) := (x, y) ∈ W ∨ (y, x) ∈ W
  have inW {x y : ℕ} (h : (x, y) ∈ W) : x ∈ S ∧ y ∈ S ∧ x < y ∧ F x y :=
    edge_iff.mp (allowed h)
  refine ⟨T, ⟨?_, fun _ _ h => Or.symm h⟩, ?_, ?_⟩
  · rintro x (h | h) <;> exact (lt_irrefl x) (inW h).2.2.1
  · rw [← size]
    congr 1
    ext ⟨x, y⟩
    rw [edge_iff]
    constructor
    · rintro ⟨_, _, lt, h | h⟩
      · exact h
      · exact (lt.asymm (inW h).2.2.1).elim
    · intro h
      obtain ⟨hx, hy, lt, _⟩ := inW h
      exact ⟨hx, hy, lt, Or.inl h⟩
  · intro x hx y hy e
    rcases lt_trichotomy x y with lt | rfl | lt
    · exact Or.inl (inc (edge_iff.mpr ⟨hx, hy, lt, e⟩))
    · exact (g.1 _ e).elim
    · exact Or.inr (inc (edge_iff.mpr ⟨hy, hx, lt, g.2 _ _ e⟩))

private def star (x y : ℕ) : Prop := x ≠ y ∧ (x = 0 ∨ y = 0)
private def twin (x y : ℕ) : Prop := x ≠ y ∧ (x = 0 ∨ y = 0 ∨ x = 1 ∨ y = 1)

private lemma star_simple : Simple star :=
  ⟨fun _ e => e.1 rfl, fun _ _ e => ⟨e.1.symm, e.2.symm⟩⟩

private lemma twin_simple : Simple twin := by
  unfold Simple twin
  grind

private lemma star_count (z : 0 ∈ S) : (edges star S).card + 1 = S.card := by
  have hub : Hub star S 0 := fun _ _ h => ⟨h.symm, Or.inl rfl⟩
  have empty : edges star (S.erase 0) = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro ⟨x, y⟩ h
    obtain ⟨hx, hy, _, _, e⟩ := edge_iff.mp h
    exact e.elim (mem_erase.mp hx).1 (mem_erase.mp hy).1
  rw [hub_count star_simple hub z, empty, card_empty, zero_add, card_erase_add_one z]

private lemma twin_count (z : 0 ∈ S) (o : 1 ∈ S) :
    (edges twin S).card + 3 = 2 * S.card := by
  have h₀ : Hub twin S 0 := fun _ _ h => ⟨h.symm, Or.inl rfl⟩
  have h₁ : Hub twin (S.erase 0) 1 := fun _ _ h => ⟨h.symm, by simp⟩
  have ho : 1 ∈ S.erase 0 := mem_erase.mpr ⟨by decide, o⟩
  have empty : edges twin ((S.erase 0).erase 1) = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro ⟨x, y⟩ h
    obtain ⟨hx, hy, _, _, e⟩ := edge_iff.mp h
    simp only [mem_erase] at hx hy
    grind
  rw [hub_count twin_simple h₀ z, hub_count twin_simple h₁ ho, empty, card_empty]
  have := card_erase_add_one z
  have := card_erase_add_one ho
  omega

private lemma feasible {k : ℕ} (z : 0 ∈ S) (o : 1 ∈ S)
    (lo : S.card ≤ k + 1) (hi : k + 3 ≤ 2 * S.card) :
    ∃ E, Simple E ∧ Connected E S ∧ (edges E S).card = k := by
  have sub : edges star S ⊆ edges twin S := by
    rintro ⟨x, y⟩ h
    obtain ⟨hx, hy, lt, ne, e⟩ := edge_iff.mp h
    exact edge_iff.mpr ⟨hx, hy, lt, ne, by grind⟩
  have := star_count z
  have := twin_count z o
  obtain ⟨E, g, size, inc⟩ := complete_to star_simple sub (k := k) (by omega) (by omega)
  have hub : Hub E S 0 := fun x hx h => inc 0 z x hx ⟨h.symm, Or.inl rfl⟩
  exact ⟨E, g, hub_connected g hub z (Subset.refl _), size⟩

private lemma counterexample {k : ℕ} (z : 0 ∈ S) (o : 1 ∈ S)
    (lo : 2 * S.card ≤ k + 3) (size : (edges E S).card = k) :
    ∃ T, Simple T ∧ Connected T S ∧ (edges T S).card = k ∧ ¬Cut T S := by
  let full (x y : ℕ) := x ≠ y
  have sub (F) : edges F S ⊆ edges full S := by
    rintro ⟨x, y⟩ h
    obtain ⟨hx, hy, lt, _⟩ := edge_iff.mp h
    exact edge_iff.mpr ⟨hx, hy, lt, lt.ne⟩
  have := twin_count z o
  have hi := card_le_card (sub E)
  obtain ⟨T, g, count, inc⟩ :=
    complete_to twin_simple (sub twin) (k := k) (by omega) (by omega)
  have h₀ : Hub T S 0 := fun x hx h => inc 0 z x hx ⟨h.symm, Or.inl rfl⟩
  have h₁ : Hub T S 1 := fun x hx h => inc 1 o x hx ⟨h.symm, by simp⟩
  exact ⟨T, g, hub_connected g h₀ z (Subset.refl _), count, two_hubs g h₀ h₁ z o⟩

public theorem maximum (n : ℕ) (hn : 3 ≤ n) :
    Good n (2 * n - 4) ∧ ∀ k, Good n k → k ≤ 2 * n - 4 := by
  have z : 0 ∈ range n := mem_range.mpr (by omega)
  have o : 1 ∈ range n := mem_range.mpr (by omega)
  have := card_range n
  refine ⟨⟨feasible z o (by omega) (by omega), ?_⟩, ?_⟩
  · intro E g _ size
    by_contra safe
    have := lower g z safe
    omega
  · rintro k ⟨⟨E, _, _, size⟩, always⟩
    by_contra h
    obtain ⟨T, g, conn, count, safe⟩ := counterexample z o (by omega) size
    exact safe (always T g conn count)

public theorem solution : Good 2016 4028 ∧ ∀ k, Good 2016 k → k ≤ 4028 :=
  maximum 2016 (by decide)

end Bariz.Turkey.JTST2016.P8
