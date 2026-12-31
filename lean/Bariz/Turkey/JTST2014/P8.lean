module

public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Relation
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith

/-!
# Turkey JBMO Team Selection Test 2014, Problem 8

[Problem on AoPS](https://artofproblemsolving.com/community/c6h594601p3526785)

## Restatement

Alice and Bob take turns directing edges of a complete graph on $2014$ vertices.
Alice starts and directs one undirected edge on each turn. Bob directs between
$1$ and $1000$ undirected edges on each turn. When all edges have been directed,
Alice wins if there is a directed cycle. Does she have a winning strategy?

## Solution

**Answer.** Yes.

Say two vertices are comparable if there is a directed path from one to the other.
Alice maintains a set of pairwise comparable vertices, starting with a single vertex.
Each turn she adds a vertex $x$ of her choice from outside the set.

Indeed, suppose there is still no directed cycle. Reachability orders the vertices
in the set. Take the first vertex $y$ in this order that is incomparable with $x$.
The edge $xy$ is still free, so Alice directs it from $x$ to $y$. Now $x$ reaches
$y$ and everything after it, and was already comparable with everything before it.
If all vertices were already comparable with $x$, Alice directs any free edge.
Bob's moves cannot destroy these paths.

After $2013$ rounds all vertices are pairwise comparable, and at most
$2013\cdot1001$ of the $2013\cdot1007$ edges have been directed. Alice takes
any free edge and directs it against the path joining its ends, closing a cycle.
The cycle stays until the game ends. $\square$

## Formalization

We prove the strategy works whenever $2(b+1)<n$, where $b$ is Bob's limit
and $n$ is the number of vertices. We even allow Bob to add any set of up to
$b$ arcs, including none. A nonempty directed walk back to its start witnesses
a cycle.
-/

namespace Bariz.Turkey.JTST2014.P8

open Finset Relation

public abbrev Board (n : ℕ) := Finset (Fin n × Fin n)

variable {n b : ℕ} {E F : Board n}

@[expose] public def Reaches (E : Board n) : Fin n → Fin n → Prop :=
  TransGen (fun u v => (u, v) ∈ E)

@[expose] public def Free (E : Board n) (x y : Fin n) : Prop :=
  x ≠ y ∧ (x, y) ∉ E ∧ (y, x) ∉ E

/-- Alice wins as soon as a cycle is permanent, or by a move that wins
against every reply, including a pass. -/
public inductive Wins (b : ℕ) : Board n → Prop where
  | cycle {E : Board n} (x : Fin n) (path : Reaches E x x) : Wins b E
  | play {E : Board n} (x y : Fin n) (free : Free E x y)
      (next : ∀ F, insert (x, y) E ⊆ F → F.card ≤ E.card + (b + 1) → Wins b F) : Wins b E

private lemma keep (h : E ⊆ F) {x y : Fin n} (p : Reaches E x y) : Reaches F x y :=
  TransGen.mono (fun _ _ e => h e) _ _ p

private def Related (E : Board n) (x y : Fin n) := Reaches E x y ∨ Reaches E y x

private def Chain (E : Board n) (C : Finset (Fin n)) :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → Related E x y

/-- An element that can reach the rest of a finite chain. -/
private lemma first (C : Finset (Fin n)) (hc : Chain E C) (hne : C.Nonempty) :
    ∃ y ∈ C, ∀ z ∈ C, z ≠ y → Reaches E y z := by
  induction C using Finset.induction_on with
  | empty => simp at hne
  | @insert x C hx ih =>
    have old := subset_insert x C
    by_cases h : C.Nonempty
    · obtain ⟨y, hy, lead⟩ := ih (fun u hu v hv => hc u (old hu) v (old hv)) h
      rcases hc x (mem_insert_self _ _) y (old hy) (by rintro rfl; contradiction) with p | p
      · refine ⟨x, mem_insert_self _ _, fun z hz ne => ?_⟩
        by_cases e : z = y
        · exact e.symm ▸ p
        · exact p.trans (lead z ((mem_insert.mp hz).resolve_left ne) e)
      · refine ⟨y, old hy, fun z hz ne => ?_⟩
        rcases mem_insert.mp hz with rfl | hz
        · exact p
        · exact lead z hz ne
    · rw [not_nonempty_iff_eq_empty.mp h]
      simp

private lemma available (h : 2 * E.card + n < n * n) : ∃ x y, Free E x y := by
  let D := (univ : Finset (Fin n)).image (fun i => (i, i))
  have hd : D.card ≤ n := by simpa using (card_image_le (s := univ)
    (f := fun i : Fin n => (i, i)))
  have size : (E ∪ E.image Prod.swap ∪ D).card < (univ : Board n).card := by
    have := card_union_le (E ∪ E.image Prod.swap) D
    have := card_union_le E (E.image Prod.swap)
    have := card_image_le (s := E) (f := Prod.swap)
    rw [card_univ, Fintype.card_prod, Fintype.card_fin]
    omega
  obtain ⟨⟨x, y⟩, _, outside⟩ := exists_mem_notMem_of_card_lt_card size
  refine ⟨x, y, ?_, fun e => outside (mem_union_left _ (mem_union_left _ e)),
    fun e => outside (mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨(y, x), e, rfl⟩)))⟩
  rintro rfl
  exact outside (mem_union_right _ (mem_image.mpr ⟨x, mem_univ _, rfl⟩))

private lemma extend (C : Finset (Fin n)) (hc : Chain E C) (x : Fin n) (hx : x ∉ C)
    (can : ∃ u v, Free E u v) :
    ∃ u v, Free E u v ∧ ∀ F : Board n, insert (u, v) E ⊆ F → Chain F (insert x C) := by
  classical
  let I := C.filter (fun z => ¬Related E x z)
  have persists {F : Board n} {u v : Fin n} (sub : E ⊆ F) (p : Related E u v) : Related F u v :=
    p.imp (keep sub) (keep sub)
  have gain : ∃ u v, Free E u v ∧ ∀ F : Board n, insert (u, v) E ⊆ F →
      ∀ z ∈ C, z ≠ x → Related F x z := by
    by_cases hi : I.Nonempty
    · obtain ⟨y, hy, lead⟩ := first I
        (fun u hu v hv => hc u (mem_filter.mp hu).1 v (mem_filter.mp hv).1) hi
      have miss := (mem_filter.mp hy).2
      have eq : x ≠ y := fun e => hx (e.symm ▸ (mem_filter.mp hy).1)
      refine ⟨x, y, ⟨eq, fun e => miss (.inl (.single e)), fun e => miss (.inr (.single e))⟩,
        fun F sub z hz _ => ?_⟩
      have old := (subset_insert _ _).trans sub
      by_cases h : Related E x z
      · exact persists old h
      have arrow : Reaches F x y := .single (sub (mem_insert_self _ _))
      by_cases e : z = y
      · exact .inl (e.symm ▸ arrow)
      exact .inl (arrow.trans (keep old (lead z (mem_filter.mpr ⟨hz, h⟩) e)))
    · obtain ⟨u, v, free⟩ := can
      refine ⟨u, v, free, fun _ sub z hz _ => persists ((subset_insert _ _).trans sub) ?_⟩
      exact Classical.byContradiction fun h => hi ⟨z, mem_filter.mpr ⟨hz, h⟩⟩
  obtain ⟨u, v, free, gain⟩ := gain
  refine ⟨u, v, free, fun F sub i hi j hj ne => ?_⟩
  rcases mem_insert.mp hi with rfl | hiC
  · exact gain F sub j ((mem_insert.mp hj).resolve_left ne.symm) ne.symm
  rcases mem_insert.mp hj with rfl | hjC
  · exact Or.symm (gain F sub i hiC ne)
  exact persists ((subset_insert _ _).trans sub) (hc i hiC j hjC ne)

private lemma close (h : ∀ x y, x ≠ y → Related E x y) (can : ∃ x y, Free E x y) :
    Wins b E := by
  obtain ⟨x, y, free⟩ := can
  rcases h x y free.1 with p | p
  · apply Wins.play y x ⟨free.1.symm, free.2.2, free.2.1⟩
    intro F sub _
    exact .cycle x ((keep ((subset_insert _ _).trans sub) p).tail (sub (mem_insert_self _ _)))
  · apply Wins.play x y free
    intro F sub _
    exact .cycle y ((keep ((subset_insert _ _).trans sub) p).tail (sub (mem_insert_self _ _)))

private lemma strategy (k : ℕ) (C : Finset (Fin n)) (hc : Chain E C)
    (size : C.card + k = n) (time : 2 * (E.card + k * (b + 1)) + n < n * n) : Wins b E := by
  have can := available (E := E) (by omega)
  induction k generalizing E C with
  | zero =>
    have full : C = univ := eq_univ_of_card _ (by simpa using size)
    subst C
    exact close (fun x y => hc x (mem_univ _) y (mem_univ _)) can
  | succ k ih =>
    obtain ⟨x, _, hx⟩ := exists_mem_notMem_of_card_lt_card
      (s := C) (t := univ) (by simp; omega)
    obtain ⟨u, v, free, grow⟩ := extend C hc x hx can
    apply Wins.play u v free
    intro F sub moves
    rw [Nat.succ_mul k] at time
    exact ih _ (grow F sub) (by rw [card_insert_of_notMem hx]; omega) (by omega)
      (available (by omega))

public theorem alice (h : 2 * (b + 1) < n) : Wins b (∅ : Board n) := by
  let x : Fin n := ⟨0, by omega⟩
  apply strategy (n - 1) {x}
  · simp [Chain]
  · rw [card_singleton]
    omega
  · rw [card_empty, zero_add]
    have t : n - 1 + 1 = n := by omega
    nlinarith [Nat.mul_lt_mul_of_pos_left h (show 0 < n - 1 by omega)]

public theorem solution : Wins 1000 (∅ : Board 2014) := alice (by decide)

end Bariz.Turkey.JTST2014.P8
