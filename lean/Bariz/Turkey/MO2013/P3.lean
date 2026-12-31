module

public import Mathlib.Logic.Relation
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Range
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Prod

/-!
# Turkey Mathematical Olympiad 2013, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h564742p3301767)

## Restatement

A connected simple undirected graph has $100$ vertices and $2013$ edges.
Two vertices $A,B$ cannot be joined by a path of one or two edges. The edges
are coloured with $n$ colours so that every pair of vertices can be joined by
a monochromatic path. Find the largest possible $n$.

## Solution

**Answer.** $1915$.

Each vertex $v$ other than $A,B$ is a non-neighbour of at least one of
them. Assign $v$ to the colour of a monochromatic path from such a
non-neighbour to $v$.

Consider a colour used on $e$ edges. If $A$ and $B$ lie in the same
component of this colour, that component contains every assigned vertex
and both $A$ and $B$. Since it has at most $e+1$ vertices, at most $e-1$
are assigned to this colour.

Otherwise the two components of $A,B$ together have at most $e+2$
vertices. If any vertex is assigned to this colour, look at the first edge
of its path. The neighbour reached along this edge cannot be assigned
to the colour. It is adjacent to the starting vertex, and the other
starting vertex cannot reach it in this colour. Excluding this neighbour
and $A,B$ again leaves at most $e-1$ assigned vertices. The same bound
holds if none are assigned since $e\ge1$.

Summing over the colours gives $98\le2013-n$.

To attain equality, take vertices numbered $0$ through $99$. Join $1$
to $0,2,3,\ldots,98$, and join $2$ to $99$. Use one colour for this
tree. Add any $1914$ edges between the sets $\{3,\ldots,50\}$ and
$\{51,\ldots,98\}$, giving each a new colour. There are $48^2$ available
edges, and $0$ and $99$ remain at distance three. $\square$
-/

namespace Bariz.Turkey.MO2013.P3

open Finset Relation

public abbrev Colour := Finset (ℕ × ℕ)

@[expose] public def Adj (E : Colour) (x y : ℕ) : Prop := (x, y) ∈ E ∨ (y, x) ∈ E

public abbrev Reach (E : Colour) := ReflTransGen (Adj E)

/-- Each undirected edge occurs once, with its smaller endpoint written first.
The nonempty colour classes form a partition of all the edges. -/
@[expose] public def Valid (n : ℕ) (C : Finset Colour) : Prop :=
  (∀ E ∈ C, E.Nonempty ∧ ∀ e ∈ E, e.1 < e.2 ∧ e.2 < n) ∧
  (∀ E ∈ C, ∀ F ∈ C, E ≠ F → Disjoint E F) ∧
  (∀ x < n, ∀ y < n, x ≠ y → ∃ E ∈ C, Reach E x y) ∧
  ∃ a < n, ∃ b < n, a ≠ b ∧ (∀ E ∈ C, ¬Adj E a b) ∧
    ∀ x, ¬((∃ E ∈ C, Adj E a x) ∧ ∃ E ∈ C, Adj E b x)

variable {E : Colour} {x y a b n : ℕ} {S T : Finset ℕ}

private lemma reverse (h : Reach E x y) : Reach E y x := by
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact .head (Or.symm e) ih

private def Covered (E : Colour) (S T : Finset ℕ) : Prop :=
  ∀ v ∈ T, ∃ u ∈ S, Reach E u v

private lemma crossing (cov : Covered E S T) (proper : ¬T ⊆ S) :
    ∃ x ∈ S, ∃ y ∉ S, Adj E x y := by
  by_contra! no
  apply proper
  intro v hv
  obtain ⟨u, hu, path⟩ := cov v hv
  clear hv cov proper
  induction path with
  | refl => exact hu
  | tail _ edge ih => exact by_contra fun h => no _ ih _ h edge

private def inside (E : Colour) (S : Finset ℕ) :=
  E.filter fun e => e.1 ∈ S ∧ e.2 ∈ S

private lemma increase (hx : x ∈ S) (hy : y ∉ S) (edge : Adj E x y) :
    #(inside E S) < #(inside E (insert y S)) := by
  apply card_lt_card
  constructor
  · intro e he
    obtain ⟨mem, l, r⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨mem, mem_insert_of_mem l, mem_insert_of_mem r⟩
  · intro sub
    rcases edge with h | h
    · have mem := sub (show (x, y) ∈ inside E (insert y S) by simp [inside, h, hx])
      exact hy (mem_filter.mp mem).2.2
    · have mem := sub (show (y, x) ∈ inside E (insert y S) by simp [inside, h, hx])
      exact hy (mem_filter.mp mem).2.1

/-- Starting at a collection of roots, reach each new vertex along a fresh edge. -/
private lemma grow (cov : Covered E S T) : #T + #(inside E S) ≤ #S + #E := by
  induction k : #E - #(inside E S) using Nat.strong_induction_on generalizing S with
  | ind j ih =>
    by_cases sub : T ⊆ S
    · exact Nat.add_le_add (card_le_card sub) (card_le_card (filter_subset _ _))
    obtain ⟨u, hu, v, hv, edge⟩ := crossing cov sub
    have lt := increase hu hv edge
    have le : #(inside E (insert v S)) ≤ #E := card_le_card (filter_subset _ _)
    have cov' : Covered E (insert v S) T := by
      intro w hw
      obtain ⟨z, hz, path⟩ := cov w hw
      exact ⟨z, mem_insert_of_mem hz, path⟩
    have := ih _ (show #E - #(inside E (insert v S)) < j by omega) cov' rfl
    rw [card_insert_of_notMem hv] at this
    omega

private lemma size (cov : Covered E S T) : #T ≤ #S + #E := by
  have := grow cov
  omega

private noncomputable def assigned (n a b : ℕ) (E : Colour) : Finset ℕ := by
  classical
  exact (range n).filter fun v =>
    v ≠ a ∧ v ≠ b ∧ ((Reach E a v ∧ ¬Adj E a v) ∨ (Reach E b v ∧ ¬Adj E b v))

private lemma mem_assigned : x ∈ assigned n a b E ↔ x < n ∧ x ≠ a ∧ x ≠ b ∧
    ((Reach E a x ∧ ¬Adj E a x) ∨ (Reach E b x ∧ ¬Adj E b x)) := by
  classical
  simp [assigned]

private lemma loss (n : ℕ) (ne : a ≠ b) (used : E.Nonempty) :
    #(assigned n a b E) + 1 ≤ #E := by
  let T := insert a (insert b (assigned n a b E))
  have paths (v : ℕ) (hv : v ∈ T) : Reach E a v ∨ Reach E b v := by
    simp only [T, mem_insert, mem_assigned] at hv
    rcases hv with rfl | rfl | ⟨_, _, _, (⟨path, _⟩ | ⟨path, _⟩)⟩
    · exact .inl .refl
    · exact .inr .refl
    · exact .inl path
    · exact .inr path
  have hT : #T = #(assigned n a b E) + 2 := by
    have ha : a ∉ insert b (assigned n a b E) := by simp [mem_assigned, ne]
    have hb : b ∉ assigned n a b E := by simp [mem_assigned]
    unfold T
    rw [card_insert_of_notMem ha, card_insert_of_notMem hb]
  by_cases conn : Reach E a b
  · have cov : Covered E {a} T := by
      intro v hv
      refine ⟨a, mem_singleton_self _, ?_⟩
      exact (paths v hv).elim id (conn.trans ·)
    have h := size cov
    rw [card_singleton] at h
    omega
  let S : Finset ℕ := {a, b}
  have hs : #S = 2 := by simp [S, ne]
  have cov : Covered E S T := by
    intro v hv
    rcases paths v hv with h | h
    · exact ⟨a, by simp [S], h⟩
    · exact ⟨b, by simp [S], h⟩
  by_cases sub : T ⊆ S
  · have := card_le_card sub
    have := card_pos.mpr used
    omega
  obtain ⟨u, hu, v, hv, edge⟩ := crossing cov sub
  have outside : v ∉ T := by
    simp only [S, mem_insert, mem_singleton] at hu hv
    simp only [T, mem_insert, mem_assigned]
    rintro (h | h | ⟨_, _, _, (⟨path, miss⟩ | ⟨path, miss⟩)⟩)
    · exact hv (.inl h)
    · exact hv (.inr h)
    · rcases hu with rfl | rfl
      · exact miss edge
      · exact conn (path.tail (Or.symm edge))
    · rcases hu with rfl | rfl
      · exact conn (.head edge (reverse path))
      · exact miss edge
  have cov' : Covered E S (insert v T) := by
    intro w hw
    rcases mem_insert.mp hw with rfl | h
    · exact ⟨u, hu, .single edge⟩
    · exact cov w h
  have := size cov'
  rw [card_insert_of_notMem outside] at this
  omega

public theorem bound {C : Finset Colour} (h : Valid n C) :
    #C + n ≤ (∑ E ∈ C, #E) + 2 := by
  obtain ⟨classes, _, paths, a, ha, b, hb, ne, _, far⟩ := h
  let U := C.biUnion (assigned n a b)
  have cover : range n ⊆ insert a (insert b U) := by
    intro v hv
    have vn := mem_range.mp hv
    simp only [mem_insert]
    by_cases va : v = a
    · exact .inl va
    by_cases vb : v = b
    · exact .inr (.inl vb)
    right
    right
    apply mem_biUnion.mpr
    by_cases edge : ∃ E ∈ C, Adj E a v
    · obtain ⟨E, he, path⟩ := paths b hb v vn (Ne.symm vb)
      exact ⟨E, he, mem_assigned.mpr ⟨vn, va, vb, .inr
        ⟨path, fun e => far v ⟨edge, E, he, e⟩⟩⟩⟩
    · obtain ⟨E, he, path⟩ := paths a ha v vn (Ne.symm va)
      exact ⟨E, he, mem_assigned.mpr ⟨vn, va, vb, .inl
        ⟨path, fun e => edge ⟨E, he, e⟩⟩⟩⟩
  have c := card_le_card cover
  rw [card_range] at c
  have u : #U ≤ ∑ E ∈ C, #(assigned n a b E) := card_biUnion_le
  have s : (∑ E ∈ C, (#(assigned n a b E) + 1)) ≤ ∑ E ∈ C, #E :=
    sum_le_sum fun E he => loss n ne (classes E he).1
  rw [sum_add_distrib, sum_const, Nat.nsmul_eq_mul, mul_one] at s
  have := card_insert_le a (insert b U)
  have := card_insert_le b U
  omega

private def tree : Colour :=
  insert (0, 1) (insert (2, 99) ((Icc 2 98).image (fun j => (1, j))))

private lemma inTree : (x, y) ∈ tree ↔ (x = 0 ∧ y = 1) ∨ (x = 2 ∧ y = 99) ∨
    (x = 1 ∧ 2 ≤ y ∧ y ≤ 98) := by
  simp [tree, eq_comm, and_comm]

private lemma cardTree : #tree = 99 := by
  have eq : Function.Injective (fun j : ℕ => ((1 : ℕ), j)) := fun _ _ h => congrArg Prod.snd h
  unfold tree
  rw [card_insert_of_notMem (by simp), card_insert_of_notMem (by simp),
    card_image_of_injective _ eq, Nat.card_Icc]

private lemma pathTo (v : ℕ) (hv : v < 100) : Reach tree 1 v := by
  by_cases last : v = 99
  · subst v
    have first : Reach tree 1 2 := .single (.inl (inTree.mpr (by decide)))
    exact first.tail (.inl (inTree.mpr (by decide)))
  by_cases same : v = 1
  · subst v
    exact .refl
  apply ReflTransGen.single
  by_cases zero : v = 0
  · exact .inr (inTree.mpr (.inl ⟨zero, rfl⟩))
  · exact .inl (inTree.mpr (.inr (.inr ⟨rfl, by omega, by omega⟩)))

private def extra : Colour := Icc 3 50 ×ˢ Icc 51 98

private lemma extras {e : ℕ × ℕ} (he : e ∈ extra) :
    3 ≤ e.1 ∧ e.1 ≤ 50 ∧ 51 ≤ e.2 ∧ e.2 ≤ 98 := by
  simp only [extra, mem_product, mem_Icc] at he
  exact ⟨he.1.1, he.1.2, he.2⟩

private lemma construction : ∃ C : Finset Colour, Valid 100 C ∧
    (∑ E ∈ C, #E) = 2013 ∧ #C = 1915 := by
  have enough : 1914 ≤ #extra := by
    rw [extra, card_product, Nat.card_Icc, Nat.card_Icc]
    decide
  obtain ⟨D, sub, count⟩ := exists_subset_card_eq enough
  let F := D.image (fun e => ({e} : Colour))
  have cF : #F = 1914 := (card_image_of_injective _ singleton_injective).trans count
  have single {E : Colour} (he : E ∈ F) : ∃ e ∈ extra, E = {e} := by
    obtain ⟨e, h, rfl⟩ := mem_image.mp he
    exact ⟨e, sub h, rfl⟩
  have dis {E : Colour} (he : E ∈ F) : Disjoint tree E := by
    obtain ⟨⟨u, v⟩, hv, rfl⟩ := single he
    have h := extras hv
    rw [disjoint_singleton_right, inTree]
    omega
  have ones (E : Colour) (he : E ∈ F) : #E = 1 := by
    obtain ⟨_, _, rfl⟩ := single he
    exact card_singleton _
  have fresh : tree ∉ F := fun h => by have := ones tree h; rw [cardTree] at this; omega
  have endpoints {E : Colour} (he : E ∈ insert tree F) {x y : ℕ} (e : Adj E x y) :
      (x = 0 → y = 1) ∧ (x = 99 → y = 2) := by
    rcases mem_insert.mp he with rfl | h
    · simp only [Adj, inTree] at e
      omega
    obtain ⟨⟨u,v⟩, hv, rfl⟩ := single h
    have h' := extras hv
    simp only [Adj, mem_singleton, Prod.mk.injEq] at e
    omega
  refine ⟨insert tree F, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro E he
    rcases mem_insert.mp he with eq | h
    · subst E
      refine ⟨card_pos.mp (by rw [cardTree]; decide), ?_⟩
      rintro ⟨u, v⟩ e
      rw [inTree] at e
      dsimp
      omega
    · obtain ⟨e, he', rfl⟩ := single h
      refine ⟨singleton_nonempty _, ?_⟩
      intro w hw
      rw [mem_singleton] at hw
      subst w
      have := extras he'
      omega
  · intro E he G hg ne
    rcases mem_insert.mp he with e | h <;> rcases mem_insert.mp hg with g | h'
    · exact (ne (e.trans g.symm)).elim
    · exact e ▸ dis h'
    · exact g ▸ (dis h).symm
    · obtain ⟨u, _, rfl⟩ := single h
      obtain ⟨v, _, rfl⟩ := single h'
      simpa using (show u ≠ v from fun h => ne (congrArg singleton h))
  · intro u hu v hv _
    exact ⟨tree, mem_insert_self .., (reverse (pathTo u hu)).trans (pathTo v hv)⟩
  · refine ⟨0, by decide, 99, by decide, by decide, ?_, ?_⟩
    · intro E he e
      exact (by decide : 99 ≠ 1) ((endpoints he e).1 rfl)
    · rintro x ⟨⟨E, he, hu⟩, ⟨G, hg, hv⟩⟩
      have := (endpoints he hu).1 rfl
      have := (endpoints hg hv).2 rfl
      omega
  · rw [sum_insert fresh, cardTree, sum_congr rfl ones, sum_const, cF]
    decide
  · rw [card_insert_of_notMem fresh, cF]

@[expose] public def Possible (k : ℕ) : Prop :=
  ∃ C : Finset Colour, Valid 100 C ∧ (∑ E ∈ C, #E) = 2013 ∧ #C = k

public theorem solution : Possible 1915 ∧ ∀ k, Possible k → k ≤ 1915 := by
  refine ⟨construction, ?_⟩
  rintro k ⟨C, valid, edges, rfl⟩
  have := bound valid
  omega

end Bariz.Turkey.MO2013.P3
