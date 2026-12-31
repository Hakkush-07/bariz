module

public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Relation
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Max

/-!
# Turkey Team Selection Test 2013, Problem 9

[Problem on AoPS](https://artofproblemsolving.com/community/c6h527850p3000064)

## Restatement

A country has $n$ cities. Some pairs of cities are connected by two-way flights,
every city has direct flights to at least $k$ other cities, and any city can
be reached from any other. Prove that the flights can be assigned to $n-k$
airlines so that between any two cities there is a route using at most one
flight of each airline.

## Solution

Think of the cities as vertices and the airlines as colours. If $k=n-1$, one
colour suffices. Otherwise proceed as follows.

Choose a connected set $S$ of $n-k-1$ vertices by starting with one vertex
and adding neighbours one at a time. Give each edge of a spanning tree of $S$
its own colour. We have two colours left, say red and blue.

Order the $k+1$ vertices outside $S$ arbitrarily. If $x$ misses $t$ of the
other outside vertices, it has at most $k-t$ neighbours outside and hence at
least $t$ neighbours in $S$. So we can do the following.

* If $x$ has a non-neighbour before it, colour one edge from $x$ to $S$ blue.
* Colour all remaining edges from $x$ to $S$ red.

Now take two nonadjacent outside vertices $x,y$ with $x$ before $y$. We can
enter $S$ from $y$ along a blue edge. We can also enter from $x$ along a red
edge. Indeed, if $x$ already used an edge for blue, it misses at least two
outside vertices. Joining the two entry points in the tree gives the desired
route.

It remains to connect each outside vertex to $S$. Choose any edge from outside
to $S$, say $za$ with $a\in S$, and give all edges between outside vertices
the other of red and blue. A vertex with no neighbour in $S$ is adjacent to
every other outside vertex, so it can enter $S$ via $z$. From there the tree
takes it to any vertex in $S$. Adjacent vertices can always use their direct
flight. Colour any unused edges arbitrarily. $\square$
-/

namespace Bariz.Turkey.TST2013.P9

open Finset Relation

variable {n k : ℕ}

/-- Each edge represents a two-way flight. -/
public structure Network (n k : ℕ) where
  edge : Fin n → Fin n → Prop
  simple : ∀ x, ¬edge x x
  reverse : ∀ {x y}, edge x y → edge y x
  connected : ∀ x y, ReflTransGen edge x y
  degree : ∀ x, ∃ D : Finset (Fin n), k ≤ D.card ∧ ∀ y ∈ D, edge x y

public abbrev Colouring (n : ℕ) := Fin n → Fin n → ℕ

/-- A route using precisely the colours C, with no colour used twice. -/
public inductive Route (G : Network n k) (f : Colouring n) :
    Fin n → Fin n → Finset ℕ → Prop where
  | stay (x) : Route G f x x ∅
  | fly {x y} (edge : G.edge x y) : Route G f x y {f x y}
  | join {x y z C D} (left : Route G f x y C) (right : Route G f y z D)
      (disjoint : Disjoint C D) : Route G f x z (C ∪ D)

@[expose] public def Works (G : Network n k) (f : Colouring n) : Prop :=
  (∀ x y, f x y = f y x) ∧ (∀ x y, f x y < n - k) ∧ ∀ x y, ∃ C, Route G f x y C

variable (G : Network n k) {S : Finset (Fin n)} {x y : Fin n} {f : Colouring n} {t : ℕ}

private lemma back (symm : ∀ x y, f x y = f y x) {C : Finset ℕ} (path : Route G f x y C) :
    Route G f y x C := by
  induction path with
  | stay x => exact .stay _
  | @fly x y e =>
    rw [symm x y]
    exact .fly (G.reverse e)
  | join _ _ disjoint left right =>
    rw [union_comm]
    exact .join right left disjoint.symm

private lemma bridge (ne : S.Nonempty) (small : S.card < n) :
    ∃ a ∈ S, ∃ z ∉ S, G.edge a z := by
  obtain ⟨x, hx⟩ := ne
  obtain ⟨y, yu, hy⟩ := exists_mem_notMem_of_card_lt_card (s := S) (t := univ) (by simpa)
  by_contra! no
  apply hy
  clear hy yu
  induction G.connected x y with
  | refl => exact hx
  | tail _ edge ih => exact Classical.byContradiction fun h => no _ ih _ h edge

/-- A rooted tree uses the time of addition of the later endpoint as edge colour. -/
private def Tree (S : Finset (Fin n)) (h : Fin n → ℕ) (t : ℕ) : Prop :=
  S.card = t + 1 ∧ (∀ x ∈ S, h x ≤ t) ∧
    ∀ f : Colouring n, (∀ x ∈ S, ∀ y ∈ S, f x y = max (h x) (h y)) →
      ∀ x ∈ S, ∀ y ∈ S, ∃ C, Route G f x y C ∧ ∀ i ∈ C, 0 < i ∧ i ≤ t

private lemma tree (t : ℕ) (lt : t < n) : ∃ S h, Tree G S h t := by
  induction t with
  | zero =>
    let x : Fin n := ⟨0, lt⟩
    refine ⟨{x}, fun _ => 0, by simp, fun _ _ => le_rfl, fun f _ i hi j hj => ?_⟩
    rw [mem_singleton.mp hi, mem_singleton.mp hj]
    exact ⟨∅, .stay _, by simp⟩
  | succ t ih =>
    obtain ⟨S, h, size, bound, paths⟩ := ih (by omega)
    obtain ⟨a, ha, z, hz, e⟩ := bridge G (S := S) (card_pos.mp (by omega)) (by omega)
    let H (x : Fin n) := if x = z then t + 1 else h x
    have same (x) (hx : x ∈ S) : H x = h x := by
      have ne : x ≠ z := fun e => hz (e ▸ hx)
      simp [H, ne]
    refine ⟨insert z S, H, by rw [card_insert_of_notMem hz, size], ?_, ?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · simp [H]
      · rw [same i hi]
        exact (bound i hi).trans (Nat.le_succ _)
    intro f agree x hx y hy
    have old (i) (hi : i ∈ S) : i ∈ insert z S := mem_insert_of_mem hi
    have oldPaths := paths f (fun i hi j hj => by
      rw [agree i (old i hi) j (old j hj), same i hi, same j hj])
    have az : f a z = t + 1 := by
      rw [agree _ (old _ ha) _ (mem_insert_self _ _), same _ ha]
      simp [H, max_eq_right ((bound _ ha).trans (Nat.le_succ _))]
    have za : f z a = t + 1 := by
      rw [agree _ (mem_insert_self _ _) _ (old _ ha), same _ ha]
      simp [H, max_eq_left ((bound _ ha).trans (Nat.le_succ _))]
    rcases mem_insert.mp hx with rfl | ox <;> rcases mem_insert.mp hy with rfl | oy
    · exact ⟨∅, .stay _, by simp⟩
    · obtain ⟨C, p, limit⟩ := oldPaths a ha y oy
      refine ⟨_, .join (.fly (G.reverse e)) p (disjoint_singleton_left.mpr ?_), ?_⟩
      · intro h
        have := limit _ h
        omega
      · intro i hi
        rcases mem_union.mp hi with l | r
        · rw [mem_singleton.mp l, za]
          omega
        · have := limit _ r
          omega
    · obtain ⟨C, p, limit⟩ := oldPaths x ox a ha
      refine ⟨_, .join p (.fly e) (disjoint_singleton_right.mpr ?_), ?_⟩
      · intro h
        have := limit _ h
        omega
      · intro i hi
        rcases mem_union.mp hi with l | r
        · have := limit _ l
          omega
        · rw [mem_singleton.mp r, az]
          omega
    · obtain ⟨C, p, limit⟩ := oldPaths x ox y oy
      exact ⟨C, p, fun i hi => ⟨(limit _ hi).1, (limit _ hi).2.trans (Nat.le_succ _)⟩⟩

/-- Each missing outside neighbour forces one more edge into S.
Here F lists non-neighbours outside S, including x itself. -/
private lemma entry (size : S.card + 1 + k = n) (F T : Finset (Fin n))
    (missing : ∀ z ∈ F, z ∉ S ∧ ¬G.edge x z) (many : T.card + 1 < F.card) :
    ∃ a ∈ S, a ∉ T ∧ G.edge x a := by
  obtain ⟨D, hd, neighbours⟩ := G.degree x
  by_contra! no
  have separate : Disjoint F (S \ T) :=
    disjoint_left.mpr fun z hz h => (missing z hz).1 (mem_sdiff.mp h).1
  have outside : Disjoint (F ∪ (S \ T)) D := by
    apply disjoint_left.mpr
    intro z hz h
    rcases mem_union.mp hz with l | r
    · exact (missing z l).2 (neighbours z h)
    · exact no z (mem_sdiff.mp r).1 (mem_sdiff.mp r).2 (neighbours z h)
  have count := card_le_univ ((F ∪ (S \ T)) ∪ D)
  rw [card_union_of_disjoint outside, card_union_of_disjoint separate, Fintype.card_fin] at count
  have := le_card_sdiff T S
  omega

private def Entry (S : Finset (Fin n)) (x a : Fin n) := a ∈ S ∧ G.edge x a

private lemma access (size : S.card + 1 + k = n)
    (hx : x ∉ S) (hy : y ∉ S) (ne : x ≠ y) (no : ¬G.edge x y) :
    ∃ a, Entry G S x a := by
  obtain ⟨a, ha, _, edge⟩ := entry G (x := x) size {x, y} ∅ (by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact ⟨hx, G.simple _⟩
    · exact ⟨hy, no⟩) (by rw [card_pair ne, card_empty]; decide)
  exact ⟨a, ha, edge⟩

private def Earlier (S : Finset (Fin n)) (x : Fin n) :=
  ∃ z ∉ S, z < x ∧ ¬G.edge x z

/-- Select a single neighbour for the blue edge, if needed. -/
private noncomputable def pick (S : Finset (Fin n)) (x : Fin n) : Fin n := by
  classical
  exact if h : ∃ a, Entry G S x a then Classical.choose h else x

private lemma picked (h : ∃ a, Entry G S x a) : Entry G S x (pick G S x) := by
  rw [pick, dite_eq_left h]
  exact Classical.choose_spec h

private noncomputable def paint (S : Finset (Fin n)) (x a : Fin n) : ℕ := by
  classical
  exact if Earlier G S x ∧ a = pick G S x then S.card else 0

private lemma paint_range (a : Fin n) : paint G S x a = S.card ∨ paint G S x a = 0 := by
  unfold paint
  split <;> simp

private lemma twoEntries (size : S.card + 1 + k = n)
    (hx : x ∉ S) (hy : y ∉ S) (lt : x < y) (no : ¬G.edge x y) :
    (∃ a, Entry G S x a ∧ paint G S x a = 0) ∧
    (∃ a, Entry G S y a ∧ paint G S y a = S.card) := by
  constructor
  · by_cases h : Earlier G S x
    · obtain ⟨z, hz, zx, missed⟩ := h
      obtain ⟨a, ha, ne, edge⟩ := entry G (x := x) size {z, x, y} {pick G S x} (by
        intro w hw
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exact ⟨hz, missed⟩
        · exact ⟨hx, G.simple _⟩
        · exact ⟨hy, no⟩) (by
          rw [card_insert_of_notMem (by simp [zx.ne, (zx.trans lt).ne]), card_pair lt.ne]
          rw [card_singleton]
          decide)
      exact ⟨a, ⟨ha, edge⟩, by simp [paint, mt mem_singleton.mpr ne]⟩
    · obtain ⟨a, ha⟩ := access G size hx hy lt.ne no
      exact ⟨a, ha, by simp [paint, h]⟩
  · have miss : ¬G.edge y x := fun h => no (G.reverse h)
    have h : Earlier G S y := ⟨x, hx, lt, miss⟩
    exact ⟨_, picked G (access G size hy hx lt.ne' miss), by simp [paint, h]⟩

/-- The core uses colours strictly between red (0) and blue (#S). -/
private def Inside (S : Finset (Fin n)) (f : Colouring n) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∃ C, Route G f x y C ∧ ∀ i ∈ C, 0 < i ∧ i < S.card

private lemma outer (size : S.card + 1 + k = n) (pos : 0 < S.card)
    (inner : Inside G S f) (symm : ∀ x y, f x y = f y x)
    (rules : ∀ x ∉ S, ∀ a ∈ S, f x a = paint G S x a)
    (hx : x ∉ S) (hy : y ∉ S) (lt : x < y) : ∃ C, Route G f x y C := by
  by_cases adjacent : G.edge x y
  · exact ⟨_, .fly adjacent⟩
  obtain ⟨⟨a, ha, red⟩, ⟨b, hb, blue⟩⟩ := twoEntries G size hx hy lt adjacent
  obtain ⟨C, path, limit⟩ := inner a ha.1 b hb.1
  have xa : f x a = 0 := (rules x hx a ha.1).trans red
  have by' : f b y = S.card := by rw [symm, rules y hy b hb.1, blue]
  have left : Disjoint {f x a} C :=
    disjoint_singleton_left.mpr fun h => (limit _ h).1.ne xa.symm
  have right : Disjoint ({f x a} ∪ C) {f b y} := by
    rw [disjoint_singleton_right, by', xa]
    intro h
    rcases mem_union.mp h with h | h
    · exact pos.ne' (mem_singleton.mp h)
    · exact (limit _ h).2.false
  exact ⟨_, .join (.join (.fly ha.2) path left) (.fly (G.reverse hb.2)) right⟩

private lemma enter {a z : Fin n} (size : S.card + 1 + k = n)
    (inner : Inside G S f) (rules : ∀ x ∉ S, ∀ a ∈ S, f x a = paint G S x a)
    (ha : a ∈ S) (hz : z ∉ S) (e : G.edge z a)
    (different : ∀ x ∉ S, f x z ≠ f z a ∧ (f x z = S.card ∨ f x z = 0))
    (hx : x ∉ S) (hy : y ∈ S) : ∃ C, Route G f x y C := by
  have direct (v w) (hv : v ∉ S) (hw : w ∈ S) {C : Finset ℕ}
      (limit : ∀ i ∈ C, 0 < i ∧ i < S.card) : f v w ∉ C := by
    intro h
    have := limit _ h
    rw [rules v hv w hw] at this
    rcases paint_range G (x := v) (S := S) w with l | l <;> omega
  by_cases accessX : ∃ b, Entry G S x b
  · obtain ⟨b, hb, xb⟩ := accessX
    obtain ⟨C, path, limit⟩ := inner b hb y hy
    exact ⟨_, .join (.fly xb) path (disjoint_singleton_left.mpr (direct x b hx hb limit))⟩
  have xz : G.edge x z := by
    have ne : x ≠ z := by rintro rfl; exact accessX ⟨a, ha, e⟩
    exact Classical.byContradiction fun no => accessX (access G size hx hz ne no)
  obtain ⟨C, path, limit⟩ := inner a ha y hy
  refine ⟨_, .join (.fly xz) (.join (.fly e) path
    (disjoint_singleton_left.mpr (direct z a hz ha limit))) ?_⟩
  apply disjoint_singleton_left.mpr
  intro h
  rcases mem_union.mp h with h | h
  · exact (different x hx).1 (mem_singleton.mp h)
  · have := limit _ h
    rcases (different x hx).2 with eq | eq <;> omega

private lemma combine (size : S.card + 1 + k = n) (pos : 0 < S.card)
    (inner : Inside G S f) (symm : ∀ x y, f x y = f y x)
    (rules : ∀ x ∉ S, ∀ a ∈ S, f x a = paint G S x a)
    (into : ∀ x ∉ S, ∀ y ∈ S, ∃ C, Route G f x y C) :
    ∀ x y, ∃ C, Route G f x y C := by
  have flip {i j : Fin n} : (∃ C, Route G f i j C) → ∃ C, Route G f j i C :=
    fun ⟨C, p⟩ => ⟨C, back G symm p⟩
  intro x y
  by_cases hx : x ∈ S
  · by_cases hy : y ∈ S
    · obtain ⟨C, p, _⟩ := inner x hx y hy
      exact ⟨C, p⟩
    · exact flip (into y hy x hx)
  by_cases hy : y ∈ S
  · exact into x hx y hy
  rcases lt_trichotomy x y with lt | rfl | lt
  · exact outer G size pos inner symm rules hx hy lt
  · exact ⟨_, .stay _⟩
  · exact flip (outer G size pos inner symm rules hy hx lt)

private lemma build (room : k + 1 < n) : ∃ f, Works G f := by
  obtain ⟨S, h, ht, limit, paths⟩ := tree G (n - k - 2) (by omega)
  have pos : 0 < S.card := by omega
  have size : S.card + 1 + k = n := by omega
  obtain ⟨a, ha, z, hz, e⟩ := bridge G (card_pos.mp pos) (by omega)
  let other := if paint G S z a = 0 then S.card else 0
  let f : Colouring n := fun x y =>
    if x ∈ S then
      if y ∈ S then max (h x) (h y) else paint G S y x
    else if y ∈ S then paint G S x y else other
  have symm (x y) : f x y = f y x := by
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [f, hx, hy, max_comm]
  have rules (x) (hx : x ∉ S) (y) (hy : y ∈ S) : f x y = paint G S x y := by
    simp [f, hx, hy]
  have inner : Inside G S f := by
    intro x hx y hy
    obtain ⟨C, p, bounds⟩ := paths f (fun i hi j hj => by simp [f, hi, hj]) x hx y hy
    exact ⟨C, p, fun i hi => by have := bounds i hi; omega⟩
  refine ⟨f, symm, ?_, combine G size pos inner symm rules ?_⟩
  · intro x y
    have l := paint_range G (x := x) (S := S) y
    have r := paint_range G (x := y) (S := S) x
    by_cases hx : x ∈ S
    · by_cases hy : y ∈ S
      · simp only [f, hx, hy, ↓reduceIte]
        have := limit x hx
        have := limit y hy
        omega
      · rw [symm, rules y hy x hx]
        omega
    · by_cases hy : y ∈ S
      · rw [rules x hx y hy]
        omega
      · simp only [f, hx, hy, ↓reduceIte, other]
        split <;> omega
  · intro x hx y hy
    refine enter G size inner rules ha hz (G.reverse e) ?_ hx hy
    intro i hi
    rw [rules z hz a ha]
    simp only [f, hi, hz, ↓reduceIte, other]
    split <;> omega

public theorem solution (G : Network n k) : ∃ f, Works G f := by
  by_cases room : k + 1 < n
  · exact build G room
  have full (x : Fin n) : n = k + 1 := by
    obtain ⟨D, hd, nb⟩ := G.degree x
    have miss : x ∉ D := fun hx => G.simple x (nb x hx)
    have := card_le_univ (insert x D)
    rw [card_insert_of_notMem miss, Fintype.card_fin] at this
    omega
  refine ⟨fun _ _ => 0, fun _ _ => rfl, fun x _ => ?_, ?_⟩
  · change 0 < n - k
    have := full x
    omega
  intro x y
  by_cases ne : x = y
  · subst y
    exact ⟨_, .stay _⟩
  have edge : G.edge x y := by
    by_contra h
    obtain ⟨a, ha, _⟩ := access G (S := ∅) (by rw [card_empty]; have := full x; omega)
      (notMem_empty _) (notMem_empty _) ne h
    exact notMem_empty _ ha
  exact ⟨_, .fly edge⟩

end Bariz.Turkey.TST2013.P9
