module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Turkey Mathematical Olympiad 2008, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h243728p1340054)

## Restatement

A connected network has $2008$ computers. No two cycles have a vertex in common.
A hacker takes one computer, then an administrator protects a different one.
They continue in this order. On each turn a player must claim an unclaimed computer
adjacent to one already held by that player, passing only if this is impossible.
Play ends when neither can move. What is the largest number of computers the
hacker can guarantee to take, whatever the network?

## Solution

**Answer.** $671$.

Regard each cycle as a block, with a separate one-point block for each computer
on no cycle. Every other edge is a bridge. Indeed, a second way around such an
edge would put it on a cycle. Contracting the blocks thus gives a tree.

Choose a block such that each branch leaving it has at most $1004$ computers.
To see that this is possible, cut a bridge and take a side with more than
$1004$ computers, as small as possible. Allow the whole network as well.
Use the block at the cut on that side, or any block if we took the whole
network. A branch back across the cut has size at most $1004$, and any other
branch is strictly smaller than our chosen side.

Start in this block. If the administrator never reaches it, the administrator
is confined to a single branch and the hacker gets at least $1004$ computers.
This also settles the case of a one-point block.

Now suppose the block is a cycle of length $d$. Give each vertex weight equal
to one plus the sizes of all branches attached there. We claim there is a
vertex $x$ such that every arc of $h=\lceil d/2\rceil$ consecutive vertices
containing $x$ has weight at least $671$.

Otherwise arcs of weight at most $670$ cover the cycle. Fix one of them.
In the remaining interval the other arcs cover initial or final portions,
so keeping a longest one of each kind gives a cover by three arcs.
Two cannot suffice since $2\cdot670<2008$. Each pair overlaps, since two
disjoint arcs of length $h$ would already cover the cycle. Thus for each
pair one arc contains the start of the other. These give three extra
contributions when we add the weights, even if one start lies in all three
arcs. Hence $3\cdot670\ge2008+3$, a contradiction.

Start at $x$ and take a cycle vertex whenever possible. Each player's vertices
on the cycle form a single interval. As long as the cycle is not full, the
hacker can extend this interval on at least one side. Moving first, the
hacker therefore gets at least $h$ consecutive vertices containing $x$.
If the administrator also reaches the cycle, neither player can enter a
branch attached to the other's vertices. All computers are eventually
claimed by connectivity, so the hacker gets at least $671$.

For sharpness take a hexagon and attach $668,667,667$ leaves respectively
to three alternate vertices. If the hacker starts on a leaf, protect its
neighbour. Otherwise choose three consecutive vertices containing the
starting vertex, with just one of the three large vertices in the middle.
Reflect across the line through the midpoints of the two edges bounding
this triple. The administrator starts at the reflected point and answers
every new move on the hexagon by its reflection whenever that point is
still free. On other turns take any legal move. The reflected points stay
protected, so the hacker cannot leave the triple or its leaves, at most
$3+668=671$ computers. $\square$

## Formalization

We use simple cycles in the underlying undirected graph. The lemmas
`rimAt`, `bridge` and `decompose` construct the blocks and the regions
belonging to their vertices. The two players still claim individual
computers. A proof of `Wins` is a finite tree specifying the hacker's
move and covering every legal reply until the target is reached.
-/

namespace Bariz.Turkey.MO2008.P6

/-! ### A covering argument for weighted cycles -/

open Finset

variable {d : ℕ}

/-- Number of steps in the forward direction around the cycle. -/
@[expose] public def forward (a i : Fin d) : ℕ :=
  if a.val ≤ i.val then i.val - a.val else i.val + d - a.val

/-- The first ceiling(d/2) points of the cycle starting at a, including a. -/
@[expose] public def arc (a : Fin d) : Finset (Fin d) :=
  univ.filter fun i => forward a i < (d + 1) / 2

public theorem mem_arc {a i : Fin d} : i ∈ arc a ↔ forward a i < (d + 1) / 2 := by
  rw [arc, mem_filter, and_iff_right (mem_univ i)]

private lemma forward_lt (a i : Fin d) : forward a i < d := by
  unfold forward
  split <;> omega

private lemma start_mem (a : Fin d) : a ∈ arc a := by
  rw [mem_arc]
  have := a.isLt
  simp only [forward, le_refl, ite_true, Nat.sub_self]
  omega

private lemma rotate_arc (a b i : Fin d) : i ∈ arc b ↔
    (forward a b ≤ forward a i ∧ forward a i < forward a b + (d + 1) / 2) ∨
    (forward a i < forward a b ∧ forward a i + d < forward a b + (d + 1) / 2) := by
  rw [mem_arc]
  unfold forward
  split_ifs <;> omega

/-- Fix a first arc. The remaining points form an interval, and all other arcs
meet this interval in a prefix or a suffix. Keep a longest one of each kind. -/
private lemma triple_cover (s : Finset (Fin d)) (ne : s.Nonempty)
    (cover : ∀ i, ∃ a ∈ s, i ∈ arc a) :
    ∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s, ∀ i, i ∈ arc a ∨ i ∈ arc b ∨ i ∈ arc c := by
  obtain ⟨a, ha⟩ := ne
  let left := s.filter fun j => forward a j ≤ (d + 1) / 2
  let right := s.filter fun j => (d + 1) / 2 < forward a j
  have ma : a ∈ left := mem_filter.mpr ⟨ha, (mem_arc.mp (start_mem a)).le⟩
  obtain ⟨b, hb, last⟩ := exists_max_image left (forward a) ⟨a, ma⟩
  have choose : ∃ c ∈ s, ∀ j ∈ right, (d + 1) / 2 < forward a c ∧
      forward a c ≤ forward a j := by
    by_cases hr : right.Nonempty
    · obtain ⟨c, hc, first⟩ := exists_min_image right (forward a) hr
      exact ⟨c, (mem_filter.mp hc).1, fun j hj => ⟨(mem_filter.mp hc).2, first j hj⟩⟩
    · exact ⟨a, ha, fun j hj => (hr ⟨j, hj⟩).elim⟩
  obtain ⟨c, hc, first⟩ := choose
  refine ⟨a, ha, b, (mem_filter.mp hb).1, c, hc, ?_⟩
  intro i
  by_cases inside : i ∈ arc a
  · exact .inl inside
  right
  obtain ⟨j, hj, hit⟩ := cover i
  rw [mem_arc] at inside
  rw [rotate_arc a] at hit
  have := forward_lt a j
  have := forward_lt a i
  rcases le_or_gt (forward a j) ((d + 1) / 2) with l | r
  · left
    have := last j (mem_filter.mpr ⟨hj, l⟩)
    have := (mem_filter.mp hb).2
    rw [rotate_arc a]
    omega
  · right
    have := first j (mem_filter.mpr ⟨hj, r⟩)
    rw [rotate_arc a]
    omega

private def mark (w : Fin d → ℕ) (a i : Fin d) : ℕ :=
  if i ∈ arc a then w i else 0

private lemma marked_sum (w : Fin d → ℕ) (a : Fin d) :
    ∑ i, mark w a i = ∑ i ∈ arc a, w i := by
  unfold mark
  rw [← sum_filter, filter_mem_eq_inter, univ_inter]

private lemma marked (w : Fin d → ℕ) {a i : Fin d} (h : i ∈ arc a) : mark w a i = w i :=
  ite_eq_left h

private lemma no_pair (w : Fin d → ℕ) (total : ∑ i, w i = 2008)
    (u v : Fin d) (hu : ∑ i ∈ arc u, w i ≤ 670) (hv : ∑ i ∈ arc v, w i ≤ 670)
    (every : ∀ i, i ∈ arc u ∨ i ∈ arc v) : False := by
  have each (i : Fin d) : w i ≤ mark w u i + mark w v i := by
    rcases every i with h | h <;> rw [marked w h] <;> omega
  have eq := sum_le_sum (s := univ) (fun i _ => each i)
  rw [total, sum_add_distrib, marked_sum, marked_sum] at eq
  omega

/-- For two light arcs, one of their starting points lies in both.
Otherwise they would cover the whole cycle. -/
private lemma overlap (w : Fin d → ℕ) (pos : ∀ i, 1 ≤ w i) (total : ∑ i, w i = 2008)
    (a b : Fin d) (ha : ∑ i ∈ arc a, w i ≤ 670) (hb : ∑ i ∈ arc b, w i ≤ 670) :
    1 ≤ mark w a b + mark w b a := by
  by_cases ab : b ∈ arc a
  · rw [marked w ab]
    have := pos b
    omega
  by_cases ba : a ∈ arc b
  · rw [marked w ba]
    have := pos a
    omega
  have opposite : forward a b = (d + 1) / 2 := by
    rw [mem_arc] at ab ba
    unfold forward at *
    split_ifs at * <;> omega
  exfalso
  apply no_pair w total a b ha hb
  intro i
  rw [mem_arc, rotate_arc a, opposite]
  have := forward_lt a i
  omega

/-- In a three-arc cover every pair counts a start point a second time.
The starts are distinct, so these are three extra contributions even
if two of them come from the same point. -/
public theorem weighted_cycle (hd : 3 ≤ d) (w : Fin d → ℕ)
    (pos : ∀ i, 1 ≤ w i) (total : ∑ i, w i = 2008) :
    ∃ x, ∀ a, x ∈ arc a → 671 ≤ ∑ i ∈ arc a, w i := by
  by_contra! no
  let s := univ.filter fun a => ∑ i ∈ arc a, w i ≤ 670
  have cover (i : Fin d) : ∃ a ∈ s, i ∈ arc a := by
    obtain ⟨a, hi, small⟩ := no i
    exact ⟨a, mem_filter.mpr ⟨mem_univ _, Nat.le_of_lt_succ small⟩, hi⟩
  obtain ⟨x, hx, _⟩ := cover ⟨0, by omega⟩
  obtain ⟨a, ha, b, hb, c, hc, all⟩ := triple_cover s ⟨x, hx⟩ cover
  have low (v) (hv : v ∈ s) : ∑ i ∈ arc v, w i ≤ 670 := (mem_filter.mp hv).2
  have single (i : Fin d) : w i ≤ mark w a i + mark w b i + mark w c i := by
    rcases all i with h | h | h <;> rw [marked w h] <;> omega
  have ab : a ≠ b := by
    rintro rfl
    exact no_pair w total _ _ (low _ ha) (low _ hc) (by grind)
  have ac : a ≠ c := by
    rintro rfl
    exact no_pair w total _ _ (low _ ha) (low _ hb) (by grind)
  have bc : b ≠ c := by
    rintro rfl
    exact no_pair w total _ _ (low _ ha) (low _ hb) (by grind)
  let extra := fun i => mark w a i + mark w b i + mark w c i - w i
  have upper : ∑ i, extra i ≤ 2 := by
    have eq := sum_congr (s₁ := univ) rfl (fun i _ => Nat.sub_add_cancel (single i))
    rw [sum_add_distrib, total, sum_add_distrib, sum_add_distrib,
      marked_sum, marked_sum, marked_sum] at eq
    have := low a ha
    have := low b hb
    have := low c hc
    unfold extra
    omega
  have small := (sum_le_sum_of_subset_of_nonneg (subset_univ {a, b, c})
    (f := extra) (fun _ _ _ => Nat.zero_le _)).trans upper
  rw [sum_insert (by simp [ab, ac]), sum_pair bc] at small
  have diag (u : Fin d) : mark w u u = w u := ite_eq_left (start_mem u)
  unfold extra at small
  rw [diag, diag, diag] at small
  have := overlap w pos total a b (low a ha) (low b hb)
  have := overlap w pos total b c (low b hb) (low c hc)
  have := overlap w pos total c a (low c hc) (low a ha)
  omega

/-! ### Connected arcs on the central cycle -/

@[expose] public def Near (i j : Fin d) : Prop := forward i j = 1 ∨ forward j i = 1

@[expose] public def Segment (S : Finset (Fin d)) : Prop :=
  ∀ X ⊆ S, X.Nonempty → (∃ j ∈ S, j ∉ X) → ∃ i ∈ X, ∃ j ∈ S, j ∉ X ∧ Near i j

private lemma steps_eq (a i j : Fin d) :
    forward i j =
      if forward a i ≤ forward a j then forward a j - forward a i
      else forward a j + d - forward a i := by
  unfold forward
  split_ifs <;> omega

private lemma steps_inj (a : Fin d) : Function.Injective (forward a) := by
  intro i j h
  apply Fin.ext
  unfold forward at h
  split_ifs at h <;> omega

private lemma steps_surj (a : Fin d) (k : ℕ) (hk : k < d) : ∃ i, forward a i = k := by
  by_cases h : a.val + k < d
  · refine ⟨⟨a.val + k, h⟩, ?_⟩
    unfold forward
    simp
  · refine ⟨⟨a.val + k - d, by omega⟩, ?_⟩
    unfold forward
    dsimp
    split <;> omega

/-- Viewed from a point outside the segment, its forward distances form an interval. -/
private def IntervalAt (a : Fin d) (S : Finset (Fin d)) :=
  ∀ p ∈ S, ∀ q ∈ S, ∀ r, forward a p ≤ forward a r → forward a r ≤ forward a q → r ∈ S

private lemma segment_interval {S : Finset (Fin d)} (hs : Segment S) {a} (ha : a ∉ S) :
    IntervalAt a S := by
  intro p hp q hq r l h
  by_contra hr
  let X := S.filter fun i => forward a i ≤ forward a r
  have xm (i) : i ∈ X ↔ i ∈ S ∧ forward a i ≤ forward a r := mem_filter
  have qx : q ∉ X := by
    intro hq'
    exact hr ((steps_inj a (h.antisymm ((xm q).mp hq').2)) ▸ hq)
  obtain ⟨i, hi, j, hj, jx, near⟩ :=
    hs X (filter_subset _ _) ⟨p, (xm p).mpr ⟨hp, l⟩⟩ ⟨q, hq, qx⟩
  obtain ⟨is, il⟩ := (xm i).mp hi
  have ir : forward a i ≠ forward a r := fun e => hr (steps_inj a e ▸ is)
  have ia : forward a i ≠ 0 := by
    intro e
    have eq : forward a i = forward a a := e.trans (by simp [forward])
    exact ha (steps_inj a eq ▸ is)
  have jr : ¬ forward a j ≤ forward a r := fun e => jx ((xm j).mpr ⟨hj, e⟩)
  have := forward_lt a j
  rw [Near, steps_eq a i j, steps_eq a j i] at near
  split_ifs at near <;> omega

private lemma interval_segment {S : Finset (Fin d)} {a} (h : IntervalAt a S) :
    Segment S := by
  intro X sub ne gap
  by_contra no
  have edge (i) (hi : i ∈ S) (j) (hj : j ∈ S) (step : forward i j = 1) :
      i ∈ X ↔ j ∈ X := by
    constructor
    · intro ix
      by_contra jx
      exact no ⟨i, ix, j, hj, jx, .inl step⟩
    · intro jx
      by_contra ix
      exact no ⟨j, jx, i, hi, ix, .inr step⟩
  have walk (p) (hp : p ∈ S) (q) (hq : q ∈ S) (le : forward a p ≤ forward a q) :
      p ∈ X ↔ q ∈ X := by
    generalize eq : forward a q = n at *
    induction n generalizing q with
    | zero =>
      have e := steps_inj a (show forward a p = forward a q by omega)
      rw [e]
    | succ n ih =>
      by_cases e : forward a p = forward a q
      · rw [steps_inj a e]
      have := forward_lt a q
      obtain ⟨r, er⟩ := steps_surj a n (by omega)
      have hr := h p hp q hq r (by omega) (by omega)
      have step : forward r q = 1 := by
        rw [steps_eq a]
        split <;> omega
      exact (ih r hr er (by omega)).trans (edge r hr q hq step)
  obtain ⟨p, hp⟩ := ne
  obtain ⟨q, hq, qx⟩ := gap
  rcases le_total (forward a p) (forward a q) with le | le
  · exact qx ((walk p (sub hp) q hq le).mp hp)
  · exact qx ((walk q hq p (sub hp) le).mpr hp)

/-- A gap in the complement between p and q would disconnect the original
segment when viewed from p. -/
private lemma complement (hd : 3 ≤ d) {S : Finset (Fin d)} (hs : Segment S) :
    Segment Sᶜ := by
  by_cases ne : S.Nonempty
  · obtain ⟨a, ha⟩ := ne
    apply interval_segment (a := a)
    intro p hp q hq r l h
    rw [mem_compl] at hp hq ⊢
    intro hr
    have pa : forward a p ≠ 0 := by
      intro e
      have eq : forward a p = forward a a := e.trans (by simp [forward])
      exact hp (steps_inj a eq ▸ ha)
    apply hq
    apply segment_interval hs hp r hr a ha q
    · rw [steps_eq a p r, steps_eq a p q]
      split_ifs <;> omega
    · have := forward_lt a q
      rw [steps_eq a p q, steps_eq a p a, show forward a a = 0 by simp [forward]]
      split_ifs <;> omega
  · apply interval_segment (a := ⟨0, by omega⟩)
    intro p hp q hq r l h
    exact mem_compl.mpr fun hr => ne ⟨r, hr⟩
private lemma halfArc (hd : 3 ≤ d) {S : Finset (Fin d)} (hs : Segment S)
    (size : (d + 1) / 2 ≤ #S) {x} (hx : x ∈ S) : ∃ a, x ∈ arc a ∧ arc a ⊆ S := by
  by_cases full : ∀ i, i ∈ S
  · refine ⟨x, mem_arc.mpr ?_, fun i _ => full i⟩
    rw [show forward x x = 0 by simp [forward]]
    omega
  push Not at full
  obtain ⟨a, ha⟩ := full
  obtain ⟨p, hp, first⟩ := exists_min_image S (forward a) ⟨x, hx⟩
  obtain ⟨q, hq, last⟩ := exists_max_image S (forward a) ⟨x, hx⟩
  have width : #S ≤ forward a q + 1 - forward a p := by
    rw [← card_range (forward a q + 1 - forward a p)]
    apply card_le_card_of_injOn (fun i => forward a i - forward a p)
    · intro i hi
      apply mem_range.mpr
      dsimp
      have := first i hi
      have := last i hi
      omega
    · intro i hi j hj e
      have := first i hi
      have := first j hj
      apply steps_inj a
      dsimp at e
      omega
  -- Use the latest start no later than x that still fits before the end.
  have := first x hx
  have := last x hx
  have := forward_lt a q
  let k := min (forward a x) (forward a q + 1 - (d + 1) / 2)
  obtain ⟨b, eb⟩ := steps_surj a k (by unfold k; omega)
  refine ⟨b, mem_arc.mpr ?_, ?_⟩
  · rw [steps_eq a, eb]
    unfold k
    split <;> omega
  · intro i hi
    rw [mem_arc, steps_eq a b i, eb] at hi
    unfold k at hi
    apply segment_interval hs ha p hp q hq i <;> split at hi <;> omega

/-! ### A tree of cycles and singleton blocks -/

variable {V : Type}

public structure Graph (V : Type) where
  edge : V → V → Prop
  symm : ∀ {u v}, edge u v → edge v u
  simple : ∀ u, ¬edge u u

/-- Connectivity inside a set of vertices, in cut form. -/
public def Joined (G : Graph V) (S : Finset V) : Prop :=
  ∀ X ⊆ S, X.Nonempty → (∃ v ∈ S, v ∉ X) →
    ∃ u ∈ X, ∃ v ∈ S, v ∉ X ∧ G.edge u v

/-- A branch of a block has a single edge back into the block. -/
public def Branch (G : Graph V) (p : Fin d → V) (T : Finset V) : Prop :=
  (∀ i, p i ∉ T) ∧ ∃ u ∈ T, ∃ i, ∀ x ∈ T, ∀ y ∉ T, G.edge x y → x = u ∧ y = p i

/-- Each block is a singleton or a cycle. Removing the edges of the cycle separates
the network into one region per vertex. The port of a computer is that vertex.
Every edge out of the block is a bridge, so every other computer lies beyond one. -/
public structure Block (G : Graph V) (d : ℕ) where
  shape : d = 1 ∨ 3 ≤ d
  point : Fin d → V
  port : V → Fin d
  ret : ∀ i, port (point i) = i
  cycle : ∀ i j, G.edge (point i) (point j) ↔ Near i j
  regions : ∀ u v, G.edge u v → port u = port v ∨
    (u = point (port u) ∧ v = point (port v))
  branches : ∀ v, v ≠ point (port v) → ∃ T, v ∈ T ∧ Branch G point T

public def Graph.simpleGraph (G : Graph V) : SimpleGraph V :=
  ⟨G.edge, ⟨fun _ _ e => G.symm e⟩, ⟨G.simple⟩⟩

/-- At a shared vertex the two incident edges must agree. Following a cycle
then forces the entire cycle to agree, independently of start or direction. -/
public def DisjointCycles (G : Graph V) : Prop :=
  ∀ ⦃a b⦄ (p : G.simpleGraph.Walk a a) (q : G.simpleGraph.Walk b b),
    p.IsCycle → q.IsCycle → ∀ v ∈ p.support, ∀ w, s(v, w) ∈ q.edges → s(v, w) ∈ p.edges

public def Network [Fintype V] (G : Graph V) : Prop :=
  Joined G univ ∧ DisjointCycles G

variable {G : Graph V}

/-- A vertex is either alone or on a cycle. The only incident edges that
can lie on any cycle are the two neighbouring edges of the given cycle. -/
private structure Rim (G : Graph V) (d : ℕ) where
  shape : d = 1 ∨ 3 ≤ d
  point : Fin d → V
  inj : Function.Injective point
  edges : ∀ i j, Near i j → G.edge (point i) (point j)
  only : ∀ i w ⦃b⦄ (q : G.simpleGraph.Walk b b), q.IsCycle →
    s(point i, w) ∈ q.edges → ∃ j, Near i j ∧ w = point j

private lemma rimAt (h : DisjointCycles G) (v : V) : ∃ d, ∃ R : Rim G d, ∃ i, R.point i = v := by
  by_cases onCycle : ∃ a, ∃ p : G.simpleGraph.Walk a a, p.IsCycle ∧ v ∈ p.support
  · obtain ⟨a, p, hp, hv⟩ := onCycle
    have len := hp.three_le_length
    let f := fun i : Fin p.length => p.getVert i.val
    have inj : Function.Injective f := by
      intro i j eq
      exact Fin.ext (hp.getVert_injOn' (show i.val ≤ p.length - 1 by omega)
        (show j.val ≤ p.length - 1 by omega) eq)
    have step (i j) (near : forward i j = 1) : G.edge (f i) (f j) := by
      have eq : p.getVert (i.val + 1) = f j := by
        unfold forward at near
        unfold f
        split at near
        · rw [show i.val + 1 = j.val by omega]
        · rw [show i.val + 1 = p.length by omega, show j.val = 0 by omega,
            p.getVert_zero, p.getVert_length]
      exact eq ▸ p.adj_getVert_succ i.isLt
    have only (i : Fin p.length) (w : V) {b} (q : G.simpleGraph.Walk b b)
        (hq : q.IsCycle) (e : s(f i, w) ∈ q.edges) : ∃ j, Near i j ∧ w = f j := by
      obtain ⟨k, hk, member⟩ := p.mk_mem_edges_iff_exists.mp
        (h p q hp hq (f i) (p.getVert_mem_support _) w e)
      let x : Fin p.length := ⟨k, hk⟩
      let y : Fin p.length := ⟨if k + 1 = p.length then 0 else k + 1, by split <;> omega⟩
      have step' : forward x y = 1 := by
        unfold forward
        dsimp [x, y]
        split_ifs <;> omega
      have back : p.getVert (k + 1) = f y := by
        dsimp [f, y]
        split
        · rename_i eq; rw [eq, p.getVert_length, p.getVert_zero]
        · rfl
      rw [back] at member
      change s(f x, f y) = s(f i, w) at member
      rcases Sym2.eq_iff.mp member with ⟨same, eq⟩ | ⟨eq, same⟩
      · exact ⟨y, Or.inl (inj same ▸ step'), eq.symm⟩
      · exact ⟨x, Or.inr (inj same ▸ step'), eq.symm⟩
    refine ⟨p.length, ⟨.inr len, f, inj, fun i j m =>
      m.elim (step i j) (fun e => G.symm (step j i e)), only⟩, ?_⟩
    obtain ⟨k, eq, hle⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hv
    rcases hle.eq_or_lt with rfl | lt
    · exact ⟨⟨0, by omega⟩, p.getVert_zero.trans (p.getVert_length.symm.trans eq)⟩
    · exact ⟨⟨k, lt⟩, eq⟩
  · refine ⟨1, ⟨.inl rfl, fun _ => v, fun _ _ _ => Subsingleton.elim _ _, ?_, ?_⟩, 0, rfl⟩
    · intro i j m
      simp [Near, forward, Subsingleton.elim i j] at m
    · intro i w b q hq e
      exact (onCycle ⟨b, q, hq,
        SimpleGraph.Walk.mem_support_of_mem_edges e (Sym2.mem_mk_left _ _)⟩).elim

/-- The far side of a bridge, together with the point where it attaches. -/
private def Arm (R : Rim G d) (i : Fin d) (T : Finset V) : Prop :=
  (∀ j, R.point j ∉ T) ∧ ∃ u ∈ T, ∀ x ∈ T, ∀ y ∉ T, G.edge x y → x = u ∧ y = R.point i

private lemma bridge [Finite V] (R : Rim G d) (i : Fin d) (u : V)
    (e : G.edge (R.point i) u) (other : ∀ j, Near i j → u ≠ R.point j) :
    ∃ T, u ∈ T ∧ Arm R i T := by
  classical
  let _ := Fintype.ofFinite V
  let H := G.simpleGraph.deleteEdges {s(R.point i, u)}
  let T := univ.filter (H.Reachable u)
  have inside : u ∈ T := mem_filter.mpr ⟨mem_univ _, .refl _⟩
  have outside : R.point i ∉ T := by
    intro m
    obtain ⟨b, q, hq, he⟩ :=
      SimpleGraph.adj_and_reachable_delete_edges_iff_exists_cycle
        (G := G.simpleGraph) (v := R.point i) (w := u) |>.mp ⟨e, (mem_filter.mp m).2.symm⟩
    obtain ⟨j, hj, eq⟩ := R.only i u q hq he
    exact other j hj eq
  have cut : ∀ x ∈ T, ∀ y ∉ T, G.edge x y → x = u ∧ y = R.point i := by
    intro x hx y hy xy
    by_contra h
    have adj : H.Adj x y := by
      refine SimpleGraph.deleteEdges_adj.mpr ⟨xy, fun bad => ?_⟩
      rcases Sym2.eq_iff.mp (show s(x, y) = s(R.point i,u) from bad) with ⟨eq, _⟩ | both
      · exact outside (eq ▸ hx)
      · exact h both
    exact hy (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.trans adj.reachable⟩)
  refine ⟨T, inside, ?_, u, inside, cut⟩
  intro j hj
  rcases R.shape with one | hd
  · have same : i = j := Fin.ext (by omega)
    exact outside (same.symm ▸ hj)
  have whole : Segment (univ : Finset (Fin d)) := by
    have empty : Segment (∅ : Finset (Fin d)) := by
      rintro _ s ⟨x, hx⟩
      exact (notMem_empty x (s hx)).elim
    simpa using complement hd empty
  obtain ⟨a, ha, b, _, hb, near⟩ := whole (univ.filter fun k => R.point k ∈ T)
    (subset_univ _) ⟨j, by simp [hj]⟩ ⟨i, mem_univ _, by simp [outside]⟩
  obtain ⟨eq, same⟩ := cut _ (mem_filter.mp ha).2 _
    (fun m => hb (mem_filter.mpr ⟨mem_univ _, m⟩)) (R.edges _ _ near)
  exact other a (R.inj same ▸ near.symm) eq.symm

private def Region (R : Rim G d) (v : V) (i : Fin d) : Prop :=
  v = R.point i ∨ ∃ T, v ∈ T ∧ Arm R i T

/-- If there were uncovered computers, take an edge leaving their set. -/
private lemma covered [Fintype V] (conn : Joined G univ) (R : Rim G d) (v : V) :
    ∃ i, Region R v i := by
  classical
  let X := univ.filter fun w => ¬∃ i, Region R w i
  by_contra h
  have hd := R.shape
  let j : Fin d := ⟨0, by omega⟩
  have off (k) : R.point k ∉ X := fun m => (mem_filter.mp m).2 ⟨k, .inl rfl⟩
  obtain ⟨x, hx, y, _, hy, e⟩ := conn X (subset_univ _) ⟨v, mem_filter.mpr ⟨mem_univ _, h⟩⟩
    ⟨_, mem_univ _, off j⟩
  obtain ⟨i, hi⟩ := not_not.mp (show ¬¬∃ i, Region R y i from
    fun m => hy (mem_filter.mpr ⟨mem_univ _, m⟩))
  have out := (mem_filter.mp hx).2
  rcases hi with rfl | ⟨T, yt, arm⟩
  · obtain ⟨T, xt, arm⟩ := bridge R i x (G.symm e)
      (fun k _ eq => off k (eq ▸ hx))
    exact out ⟨i, .inr ⟨T, xt, arm⟩⟩
  · obtain ⟨_, _, cut⟩ := arm.2
    have xt : x ∉ T := fun m => out ⟨i, .inr ⟨T, m, arm⟩⟩
    exact off i ((cut y yt x xt (G.symm e)).2 ▸ hx)

/-- Overlapping branches must have the same point of attachment. -/
private lemma attachment [Fintype V] (conn : Joined G univ) (R : Rim G d)
    {i j} {v} (a : Region R v i) (b : Region R v j) : i = j := by
  classical
  rcases a with rfl | ⟨S, vs, away, _, _, cut⟩ <;>
    rcases b with eq | ⟨T, vt, far, _, _, boundary⟩
  · exact R.inj eq
  · exact (far _ vt).elim
  · exact (away _ (eq ▸ vs)).elim
  obtain ⟨u, hu, w, _, hw, e⟩ := conn (S ∩ T) (subset_univ _)
    ⟨v, mem_inter.mpr ⟨vs, vt⟩⟩ ⟨_, mem_univ _, fun m => away i (mem_inter.mp m).1⟩
  obtain ⟨us, ut⟩ := mem_inter.mp hu
  have ws : w ∉ S := fun m => away j ((boundary u ut w
    (fun t => hw (mem_inter.mpr ⟨m, t⟩)) e).2 ▸ m)
  have eq := (cut u us w ws e).2
  have wt : w ∉ T := fun m => far i (eq ▸ m)
  exact R.inj (eq.symm.trans (boundary u ut w wt e).2)

private lemma decompose [Fintype V] (net : Network G) (v : V) :
    ∃ d, ∃ B : Block G d, ∃ i, B.point i = v := by
  obtain ⟨d, R, k, hk⟩ := rimAt net.2 v
  choose port owner using covered net.1 R
  have ret (i) : port (R.point i) = i := attachment net.1 R (owner _) (.inl rfl)
  have regions (u w) (e : G.edge u w) (off : u ≠ R.point (port u)) :
      port u = port w := by
    obtain ⟨T, ut, arm⟩ := (owner u).resolve_left off
    by_cases m : w ∈ T
    · exact attachment net.1 R (.inr ⟨T, m, arm⟩) (owner w)
    · obtain ⟨_, _, cut⟩ := arm.2
      rw [(cut u ut w m e).2, ret]
  refine ⟨d, ⟨R.shape, R.point, port, ret, ?_, ?_, ?_⟩, k, hk⟩
  · intro i j
    refine ⟨fun e => ?_, R.edges i j⟩
    by_contra no
    obtain ⟨_, m, away, _⟩ := bridge R i _ e
      (fun l near eq => no ((R.inj eq).symm ▸ near))
    exact away j m
  · intro u w e
    by_cases eq : port u = port w
    · exact .inl eq
    exact .inr ⟨by by_contra h; exact eq (regions u w e h),
      by by_contra h; exact eq (regions w u (G.symm e) h).symm⟩
  · intro u h
    obtain ⟨T, ut, away, x, hx, cut⟩ := (owner u).resolve_left h
    exact ⟨T, ut, away, x, hx, port u, cut⟩

private def Rooted (G : Graph V) (S : Finset V) : Prop :=
  ∃ r ∈ S, ∀ x ∈ S, ∀ y ∉ S, G.edge x y → x = r

private def Balanced (B : Block G d) : Prop :=
  ∀ T, Branch G B.point T → #T ≤ 1004

private lemma centre [Fintype V] (size : Fintype.card V = 2008) (net : Network G) :
    ∃ d, ∃ B : Block G d, Balanced B := by
  classical
  have full : #(univ : Finset V) = 2008 := by simp [size]
  obtain ⟨r₀, hr₀⟩ := card_pos.mp (show 0 < #(univ : Finset V) by omega)
  let large := (univ : Finset V).powerset.filter fun S => 1004 < #S ∧ Rooted G S
  have existsLarge : large.Nonempty := by
    refine ⟨univ, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),
      by omega, r₀, hr₀, ?_⟩⟩
    exact fun _ _ y out => (out (mem_univ y)).elim
  obtain ⟨S, hs, best⟩ := large.exists_min_image card existsLarge
  obtain ⟨_, big, r, hr, cut⟩ := mem_filter.mp hs
  obtain ⟨d, B, i, hi⟩ := decompose net r
  refine ⟨d, B, ?_⟩
  rintro T ⟨away, u, hu, j, boundary⟩
  have out : r ∉ T := hi ▸ away i
  by_contra! ht
  have hit : (T ∩ S).Nonempty := by
    have := card_union_add_card_inter T S
    have := card_le_card (subset_univ (T ∪ S))
    exact card_pos.mp (by omega)
  have sub : T ⊆ S := by
    intro x hx
    by_contra h
    obtain ⟨v, hv, w, _, hw, e⟩ := net.1 (T \ S) (subset_univ _)
      ⟨x, mem_sdiff.mpr ⟨hx, h⟩⟩ ⟨r, mem_univ _, by simp [hr]⟩
    obtain ⟨a, ha, b, _, hb, f⟩ := net.1 (T ∩ S) (subset_univ _) hit
      ⟨r, mem_univ _, by simp [out]⟩
    have noCross (s t) (st : G.edge s t) (sm : s ∈ T) (ss : s ∈ S) (tm : t ∉ S) :
        False := out ((cut s ss t tm st) ▸ sm)
    obtain ⟨vt, vs⟩ := mem_sdiff.mp hv
    obtain ⟨at', as'⟩ := mem_inter.mp ha
    have wt : w ∉ T := fun wt => hw (mem_sdiff.mpr ⟨wt, fun ws =>
      noCross w v (G.symm e) wt ws vs⟩)
    have bt : b ∉ T := fun bt => hb (mem_inter.mpr ⟨bt, by
      by_contra bs; exact noCross a b f at' as' bs⟩)
    exact vs (((boundary a at' b bt f).1.trans (boundary v vt w wt e).1.symm) ▸ as')
  have small := card_lt_card (show T ⊂ S from ⟨sub, fun rev => out (rev hr)⟩)
  have largeT : T ∈ large := mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), ht, u, hu,
    fun x hx y hy e => (boundary x hx y hy e).1⟩
  exact small.not_ge (best T largeT)

/-! ### The rules of play -/

variable [DecidableEq V]

public def Legal (G : Graph V) (S T : Finset V) (v : V) : Prop :=
  v ∉ S ∧ v ∉ T ∧ (S = ∅ ∨ ∃ u ∈ S, G.edge u v)

public def Turn (G : Graph V) (S T S' : Finset V) : Prop :=
  (∃ v, Legal G S T v ∧ S' = insert v S) ∨ (S' = S ∧ ∀ v, ¬Legal G S T v)

/-- A finite strategy tree starting with the hacker's turn. If both players
are stuck, repeating passes cannot give a finite tree unless the target was met. -/
public inductive Wins (G : Graph V) (k : ℕ) : Finset V → Finset V → Prop
  | reached {H A} : k ≤ #H → Wins G k H A
  | play {H A} (H') : Turn G H A H' →
      (∀ A', Turn G A H' A' → Wins G k H' A') → Wins G k H A

public def Guarantee (k : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : Graph V), Fintype.card V = 2008 →
    Network G → Wins G k ∅ ∅

variable {S T S' : Finset V}

private lemma someTurn (G : Graph V) (S T : Finset V) : ∃ S', Turn G S T S' := by
  by_cases h : ∃ v, Legal G S T v
  · obtain ⟨v, hv⟩ := h
    exact ⟨_, .inl ⟨v, hv, rfl⟩⟩
  · exact ⟨_, .inr ⟨rfl, fun v hv => h ⟨v, hv⟩⟩⟩

private lemma Turn.contains (t : Turn G S T S') : S ⊆ S' := by
  rcases t with ⟨_, _, rfl⟩ | ⟨rfl, _⟩
  · exact subset_insert _ _
  · exact Subset.refl _

private lemma Turn.separate (t : Turn G S T S') (h : Disjoint S T) : Disjoint S' T := by
  rcases t with ⟨_, hv, rfl⟩ | ⟨rfl, _⟩
  · exact disjoint_insert_left.mpr ⟨hv.2.1, h⟩
  · exact h

private lemma Turn.joined (t : Turn G S T S') (h : Joined G S) : Joined G S' := by
  rcases t with ⟨v, hv, rfl⟩ | ⟨rfl, _⟩
  · rintro X sub ⟨x, hx⟩ ⟨y, hy, out⟩
    by_cases middle : (X ∩ S).Nonempty ∧ ∃ j ∈ S, j ∉ X
    · obtain ⟨i, hi, j, hj, hn, e⟩ := h _ inter_subset_right middle.1
        (by obtain ⟨j, hj, hjx⟩ := middle.2
            exact ⟨j, hj, fun m => hjx (mem_inter.mp m).1⟩)
      exact ⟨i, (mem_inter.mp hi).1, j, mem_insert_of_mem hj,
        fun m => hn (mem_inter.mpr ⟨m, hj⟩), e⟩
    rcases hv.2.2 with rfl | ⟨u, hu, e⟩
    · simp only [insert_empty_eq, mem_singleton] at sub hy
      exact (out (hy.symm ▸ (mem_singleton.mp (sub hx) ▸ hx))).elim
    by_cases ux : u ∈ X
    · have eq : y = v := (mem_insert.mp hy).resolve_right fun m =>
        middle ⟨⟨u, mem_inter.mpr ⟨ux, hu⟩⟩, y, m, out⟩
      exact ⟨u, ux, y, hy, out, eq.symm ▸ e⟩
    · have eq : x = v := (mem_insert.mp (sub hx)).resolve_right fun m =>
        middle ⟨⟨x, mem_inter.mpr ⟨hx, m⟩⟩, u, hu, ux⟩
      exact ⟨x, hx, u, mem_insert_of_mem hu, ux, eq.symm ▸ G.symm e⟩
  · exact h

private lemma progress [Fintype V] (net : Network G) (hs : S.Nonempty)
    {T' : Finset V} (t : Turn G S T S') (u : Turn G T S' T') (free : S ∪ T ≠ univ) :
    #S + #T < #S' + #T' := by
  have := card_le_card t.contains
  have := card_le_card u.contains
  rcases t with ⟨v, hv, rfl⟩ | ⟨eq, ht⟩
  · rw [card_insert_of_notMem hv.1]; omega
  subst S'
  rcases u with ⟨v, hv, rfl⟩ | ⟨eq, hu⟩
  · rw [card_insert_of_notMem hv.1]; omega
  subst T'
  have outside : ∃ v ∈ (univ : Finset V), v ∉ S ∪ T := by
    by_contra! m
    exact free (Subset.antisymm (subset_univ _) (fun i hi => m i hi))
  obtain ⟨x, hx, y, _, hy, e⟩ := net.1 (S ∪ T) (subset_univ _) (hs.mono subset_union_left) outside
  rw [mem_union, not_or] at hy
  rcases mem_union.mp hx with h | h
  · exact (ht y ⟨hy.1, hy.2, .inr ⟨x, h, e⟩⟩).elim
  · exact (hu y ⟨hy.2, hy.1, .inr ⟨x, h, e⟩⟩).elim

/-! ### The hacker's strategy -/

variable (B : Block G d)

private def occupied (S : Finset V) := univ.filter fun i => B.point i ∈ S

private lemma occupies {i : Fin d} : i ∈ occupied B S ↔ B.point i ∈ S := by
  simp [occupied]

private lemma grows (h : S ⊆ S') : occupied B S ⊆ occupied B S' :=
  fun _ m => (occupies B).mpr (h ((occupies B).mp m))

private lemma atMostOne (t : Turn G S T S') :
    #(occupied B S') ≤ #(occupied B S) + 1 := by
  rcases t with ⟨v, _, rfl⟩ | ⟨rfl, _⟩
  · refine le_trans (card_le_card ?_) (card_insert_le (B.port v) (occupied B S))
    intro i hi
    rcases mem_insert.mp ((occupies B).mp hi) with e | m
    · exact mem_insert.mpr (.inl (by rw [← e, B.ret]))
    · exact mem_insert_of_mem ((occupies B).mpr m)
  · omega

private lemma enters (hs : Joined G S) (touch : (occupied B S).Nonempty)
    (u : V) (hu : u ∈ S) : B.port u ∈ occupied B S := by
  by_contra out
  obtain ⟨j, hj⟩ := touch
  let X := S.filter fun v => B.port v = B.port u
  have no : B.point j ∉ X := by
    intro h
    have eq := (mem_filter.mp h).2
    rw [B.ret] at eq
    exact out (eq ▸ hj)
  obtain ⟨v, hv, w, hw, hn, e⟩ := hs X (filter_subset _ _) ⟨u, mem_filter.mpr ⟨hu, rfl⟩⟩
    ⟨B.point j, (occupies B).mp hj, no⟩
  obtain ⟨vs, eq⟩ := mem_filter.mp hv
  rcases B.regions v w e with same | ⟨core, _⟩
  · exact hn (mem_filter.mpr ⟨hw, same.symm.trans eq⟩)
  · exact out ((occupies B).mpr (by rw [← eq, ← core]; exact vs))

private lemma interval (hs : Joined G S) : Segment (occupied B S) := by
  rintro X _ ⟨i, hi⟩ ⟨j, hj, no⟩
  rename_i sub
  let Y := S.filter fun v => B.port v ∈ X
  have start : B.point i ∈ Y := mem_filter.mpr
    ⟨(occupies B).mp (sub hi), by rwa [B.ret]⟩
  have stop : B.point j ∉ Y := fun m => no (by simpa only [B.ret] using (mem_filter.mp m).2)
  obtain ⟨u, hu, v, hv, hn, e⟩ := hs Y (filter_subset _ _) ⟨_, start⟩
    ⟨_, (occupies B).mp hj, stop⟩
  have ux := (mem_filter.mp hu).2
  have vx : B.port v ∉ X := fun m => hn (mem_filter.mpr ⟨hv, m⟩)
  rcases B.regions u v e with same | ⟨pu, pv⟩
  · exact (vx (same ▸ ux)).elim
  exact ⟨B.port u, ux, B.port v, enters B hs ⟨j, hj⟩ v hv, vx,
    (B.cycle _ _).mp (by rw [← pu, ← pv]; exact e)⟩

private lemma confined (bal : Balanced B) (hs : Joined G S)
    (off : ¬(occupied B S).Nonempty) : #S ≤ 1004 := by
  by_cases h : S.Nonempty
  · obtain ⟨u, hu⟩ := h
    have outside (i) : B.point i ∉ S := fun m => off ⟨i, (occupies B).mpr m⟩
    obtain ⟨T, ut, ht⟩ := B.branches u (fun eq => outside _ (eq ▸ hu))
    refine le_trans (card_le_card ?_) (bal T ht)
    intro x hx
    by_contra out
    obtain ⟨i, hi, j, hj, hjt, e⟩ := hs (S ∩ T) inter_subset_left
      ⟨u, mem_inter.mpr ⟨hu, ut⟩⟩ ⟨x, hx, fun m => out (mem_inter.mp m).2⟩
    obtain ⟨_, _, k, cut⟩ := ht.2
    have eq := (cut i (mem_inter.mp hi).2 j (fun m => hjt (mem_inter.mpr ⟨hj, m⟩)) e).2
    exact outside k (eq ▸ hj)
  · simp [not_nonempty_iff_eq_empty.mp h]

private lemma priority (touch : (occupied B S).Nonempty)
    (dis : Disjoint S T) (other : Joined G T) (ahead : #(occupied B T) ≤ #(occupied B S))
    (need : #(occupied B S) < (d + 1) / 2) :
    ∃ S', Turn G S T S' ∧ #(occupied B S) < #(occupied B S') := by
  have pos := card_pos.mpr touch
  have hd : 3 ≤ d := B.shape.resolve_left (by omega)
  have sub : occupied B S ⊆ (occupied B T)ᶜ := fun i hi =>
    mem_compl.mpr fun ht => disjoint_left.mp dis ((occupies B).mp hi) ((occupies B).mp ht)
  have room : ∃ j ∈ (occupied B T)ᶜ, j ∉ occupied B S := by
    by_contra! m
    have := card_le_card (show (occupied B T)ᶜ ⊆ occupied B S from m)
    rw [card_compl, Fintype.card_fin] at this
    omega
  obtain ⟨i, hi, j, hj, out, e⟩ := complement hd (interval B other) _ sub touch room
  have legal : Legal G S T (B.point j) :=
    ⟨fun m => out ((occupies B).mpr m), fun m => mem_compl.mp hj ((occupies B).mpr m),
      .inr ⟨_, (occupies B).mp hi, (B.cycle _ _).mpr e⟩⟩
  refine ⟨_, .inl ⟨_, legal, rfl⟩, card_lt_card ⟨grows B (subset_insert _ _), ?_⟩⟩
  exact fun rev => out (rev ((occupies B).mpr (mem_insert_self _ _)))

private def GoodStart [Fintype V] (x : Fin d) : Prop :=
  ∀ S : Finset V, Joined G S → B.point x ∈ S → (d + 1) / 2 ≤ #(occupied B S) →
    671 ≤ #(univ.filter fun v => B.port v ∈ occupied B S)

private lemma select [Fintype V] (size : Fintype.card V = 2008) :
    ∃ x, GoodStart B x := by
  rcases B.shape with hd | hd
  · subst d
    refine ⟨0, fun S _ hx _ => ?_⟩
    have all (v : V) : B.port v ∈ occupied B S := by
      rw [Subsingleton.elim (B.port v) 0, occupies]
      exact hx
    simp [all, size]
  let w := fun i => #(univ.filter fun v => B.port v = i)
  have pos (i) : 1 ≤ w i := card_pos.mpr ⟨B.point i, by simp [B.ret]⟩
  have total : ∑ i, w i = 2008 := by
    unfold w
    rw [sum_card_fiberwise_eq_card_filter]
    simp [size]
  obtain ⟨x, hx⟩ := weighted_cycle hd w pos total
  refine ⟨x, fun S hs start h => ?_⟩
  obtain ⟨a, ha, sub⟩ := halfArc hd (interval B hs) h ((occupies B).mpr start)
  rw [← sum_card_fiberwise_eq_card_filter]
  exact (hx a ha).trans (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => Nat.zero_le _)

private lemma finished [Fintype V] (size : Fintype.card V = 2008) (bal : Balanced B)
    {x} (good : GoodStart B x) (hs : Joined G S) (ht : Joined G T)
    (start : B.point x ∈ S) (dis : Disjoint S T) (full : S ∪ T = univ)
    (ahead : (d + 1) / 2 ≤ #(occupied B S) ∨ #(occupied B T) ≤ #(occupied B S)) :
    671 ≤ #S := by
  by_cases reach : (occupied B T).Nonempty
  · have half : (d + 1) / 2 ≤ #(occupied B S) := by
      have eq : occupied B S ∪ occupied B T = univ := by
        ext i
        simpa only [mem_union, occupies, mem_univ] using
          (show B.point i ∈ S ∪ T ↔ i ∈ (univ : Finset (Fin d)) by simp [full])
      have h := card_union_le (occupied B S) (occupied B T)
      rw [eq, card_univ, Fintype.card_fin] at h
      omega
    refine (good S hs start half).trans (card_le_card ?_)
    intro v hv
    have m : v ∈ S ∪ T := full.symm ▸ mem_univ v
    exact (mem_union.mp m).resolve_right fun vt =>
      disjoint_left.mp dis ((occupies B).mp (mem_filter.mp hv).2)
        ((occupies B).mp (enters B ht reach v vt))
  · have := confined B bal ht reach
    have h := card_union_le S T
    rw [full, card_univ, size] at h
    omega

private lemma collect [Fintype V] (size : Fintype.card V = 2008) (net : Network G)
    (bal : Balanced B) {x} (good : GoodStart B x) (S T : Finset V)
    (hs : Joined G S) (ht : Joined G T) (start : B.point x ∈ S) (dis : Disjoint S T)
    (ahead : (d + 1) / 2 ≤ #(occupied B S) ∨ #(occupied B T) ≤ #(occupied B S)) :
    Wins G 671 S T := by
  by_cases full : S ∪ T = univ
  · exact .reached (finished B size bal good hs ht start dis full ahead)
  have move : ∃ S', Turn G S T S' ∧
      ((d + 1) / 2 ≤ #(occupied B S') ∨ #(occupied B T) < #(occupied B S')) := by
    rcases le_or_gt ((d + 1) / 2) #(occupied B S) with h | h
    · obtain ⟨S', t⟩ := someTurn G S T
      exact ⟨_, t, .inl (h.trans (card_le_card (grows B t.contains)))⟩
    · have h' := ahead.resolve_left h.not_ge
      obtain ⟨S', t, grew⟩ := priority B ⟨x, (occupies B).mpr start⟩ dis ht h' h
      exact ⟨_, t, .inr (lt_of_le_of_lt h' grew)⟩
  obtain ⟨U, t, h⟩ := move
  refine .play U t fun W u => ?_
  have sep := (u.separate (t.separate dis).symm).symm
  have more := progress net ⟨_, start⟩ t u full
  have bound : #U + #W ≤ 2008 := by
    rw [← card_union_of_disjoint sep, ← size]
    exact card_le_univ _
  exact collect size net bal good U W (t.joined hs) (u.joined ht) (t.contains start) sep
    (by have := atMostOne B u; omega)
termination_by 2008 - (#S + #T)
decreasing_by omega

private lemma lower : Guarantee 671 := by
  intro V inst dec G size net
  obtain ⟨d, B, bal⟩ := centre size net
  obtain ⟨x, good⟩ := select B size
  have empty : Joined G ∅ := by
    rintro X sub ⟨v, hv⟩
    exact (notMem_empty v (sub hv)).elim
  have first : Turn G ∅ ∅ {B.point x} := .inl ⟨_, ⟨by simp, by simp, .inl rfl⟩, rfl⟩
  refine .play _ first fun T t =>
    collect B size net bal good _ _ (first.joined empty) (t.joined empty)
      (mem_singleton_self _) (t.separate (by simp)).symm (.inr ?_)
  have a := atMostOne B t
  have b := card_pos.mpr (show (occupied B {B.point x}).Nonempty from
    ⟨x, (occupies B).mpr (mem_singleton_self _)⟩)
  have h : occupied B ∅ = ∅ := by simp [occupied]
  rw [h, card_empty] at a
  omega

/-! ### The hexagon with leaves -/

private def mass (i : Fin 6) : ℕ :=
  if i = 0 then 669 else if i = 2 ∨ i = 4 then 668 else 1

private abbrev Computer := Σ i : Fin 6, Fin (mass i)

private def hub (i : Fin 6) : Computer := ⟨i, ⟨0, by unfold mass; split_ifs <;> omega⟩⟩

private lemma population : Fintype.card Computer = 2008 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  decide

private lemma hub_inj : Function.Injective hub :=
  fun _ _ eq => congrArg Sigma.fst eq

private def hex : Graph Computer where
  edge x y := (x = hub x.1 ∧ y = hub y.1 ∧ Near x.1 y.1) ∨
    (x.1 = y.1 ∧ x ≠ y ∧ (x = hub x.1 ∨ y = hub y.1))
  symm := by
    rintro x y (⟨hx, hy, near⟩ | ⟨eq, ne, h⟩)
    · exact .inl ⟨hy, hx, near.symm⟩
    · exact .inr ⟨eq.symm, ne.symm, h.symm⟩
  simple := by
    rintro x (⟨_, _, near⟩ | ⟨_, ne, _⟩)
    · simp [Near, forward] at near
    · exact ne rfl

private lemma leaf {x y : Computer} (nx : x ≠ hub x.1) (e : hex.edge x y) :
    y = hub x.1 := by
  rcases e with e | ⟨eq, _, h⟩
  · exact (nx e.1).elim
  · exact (h.resolve_left nx).trans (congrArg hub eq.symm)

private lemma spoke {x : Computer} (nx : x ≠ hub x.1) :
    hex.edge x (hub x.1) := .inr ⟨rfl, nx, .inr rfl⟩

private lemma rim (i j : Fin 6) : hex.edge (hub i) (hub j) ↔ Near i j := by
  refine ⟨?_, fun h => .inl ⟨rfl, rfl, h⟩⟩
  rintro (h | h)
  · exact h.2.2
  · exact (h.2.1 (congrArg hub h.1)).elim

private lemma twoEdges {a x : Computer} {p : hex.simpleGraph.Walk a a}
    (hp : p.IsCycle) (hx : x ∈ p.support) :
    ∃ y z, y ≠ z ∧ s(x, y) ∈ p.edges ∧ s(x, z) ∈ p.edges := by
  have loop := hp.rotate hx
  have same := p.rotate_edges x hx
  refine ⟨_, _, loop.snd_ne_penultimate, same.mem_iff.mp
    (SimpleGraph.Walk.mk_start_snd_mem_edges loop.not_nil), same.mem_iff.mp ?_⟩
  rw [Sym2.eq_swap]
  exact SimpleGraph.Walk.mk_penultimate_end_mem_edges loop.not_nil

private lemma onRim {a x : Computer} {p : hex.simpleGraph.Walk a a}
    (hp : p.IsCycle) (hx : x ∈ p.support) : x = hub x.1 := by
  by_contra h
  obtain ⟨y, z, ne, xy, xz⟩ := twoEdges hp hx
  exact ne ((leaf h (p.adj_of_mem_edges xy)).trans (leaf h (p.adj_of_mem_edges xz)).symm)

private lemma alongRim {a x y : Computer} {p : hex.simpleGraph.Walk a a}
    (hp : p.IsCycle) (xy : s(x, y) ∈ p.edges) :
    Near x.1 y.1 ∧ y = hub y.1 := by
  have hx := onRim hp (SimpleGraph.Walk.mem_support_of_mem_edges xy (Sym2.mem_mk_left _ _))
  have hy := onRim hp (SimpleGraph.Walk.mem_support_of_mem_edges xy (Sym2.mem_mk_right _ _))
  exact ⟨(rim _ _).mp (by rw [← hx, ← hy]; exact p.adj_of_mem_edges xy), hy⟩

private instance nearDec (i j : Fin 6) : Decidable (Near i j) := by unfold Near; infer_instance

private lemma uniqueHex : DisjointCycles hex := by
  intro a b p q hp hq x hx w e
  obtain ⟨y, z, ne, xy, xz⟩ := twoEdges hp hx
  obtain ⟨ny, hy⟩ := alongRim hp xy
  obtain ⟨nz, hz⟩ := alongRim hp xz
  obtain ⟨nw, hw⟩ := alongRim hq e
  have two : ∀ i j k l : Fin 6, Near i j → Near i k → Near i l →
      j ≠ k → l = j ∨ l = k := by
    intro i j k l
    unfold Near forward
    split_ifs <;> omega
  have diff : y.1 ≠ z.1 := fun eq => ne (hy.trans ((congrArg hub eq).trans hz.symm))
  rcases two _ _ _ _ ny nz nw diff with h | h
  · rwa [hw.trans ((congrArg hub h).trans hy.symm)]
  · rwa [hw.trans ((congrArg hub h).trans hz.symm)]

private lemma connectedHex : Network hex := by
  refine ⟨?_, uniqueHex⟩
  · rintro X _ ⟨x, hx⟩ ⟨y, _, hy⟩
    by_contra! no
    have closed {u v} (hu : u ∈ X) (e : hex.edge u v) : v ∈ X := by
      by_contra h
      exact no u hu v (mem_univ _) h e
    have i : hub x.1 ∈ X := by
      by_cases h : x = hub x.1
      · rwa [← h]
      exact closed hx (spoke h)
    have j : hub y.1 ∉ X := by
      by_cases h : y = hub y.1
      · rwa [← h]
      exact fun m => hy (closed m (hex.symm (spoke h)))
    have whole : Segment (univ : Finset (Fin 6)) := by
      have empty : Segment (∅ : Finset (Fin 6)) := by
        rintro _ s ⟨u, hu⟩
        exact (notMem_empty u (s hu)).elim
      simpa using complement (by decide : 3 ≤ 6) empty
    obtain ⟨u, hu, v, _, hv, e⟩ := whole (univ.filter fun k => hub k ∈ X)
      (subset_univ _) ⟨x.1, by simp [i]⟩ ⟨y.1, mem_univ _, by simp [j]⟩
    exact hv (mem_filter.mpr ⟨mem_univ _, closed (mem_filter.mp hu).2 ((rim u v).mpr e)⟩)

private structure Mirror (t : Finset (Fin 6)) (f : Fin 6 → Fin 6) : Prop where
  small : ∑ i ∈ t, mass i ≤ 671
  across : ∀ i ∈ t, f i ∉ t
  boundary : ∀ i ∈ t, ∀ j, Near i j → j ∉ t → j = f i
  reflect : ∀ i ∈ t, ∀ j ∈ t, Near i j → Near (f i) (f j)

private lemma mirrors (i : Fin 6) :
    ∃ t, ∃ f, i ∈ t ∧ Mirror t f := by
  have a : Mirror {5, 0, 1} (fun i => 3 - i) := by constructor <;> decide
  have b : Mirror {1, 2, 3} (fun i => 1 - i) := by constructor <;> decide
  have c : Mirror {3, 4, 5} (fun i => 5 - i) := by constructor <;> decide
  fin_cases i
  · exact ⟨_, _, by decide, a⟩
  · exact ⟨_, _, by decide, a⟩
  · exact ⟨_, _, by decide, b⟩
  · exact ⟨_, _, by decide, b⟩
  · exact ⟨_, _, by decide, c⟩
  · exact ⟨_, _, by decide, c⟩

private lemma capacity {t : Finset (Fin 6)} {H : Finset Computer}
    (inside : ∀ v ∈ H, v.1 ∈ t) : #H ≤ ∑ i ∈ t, mass i := by
  have maps : Set.MapsTo (fun v : Computer => v.1) ↑H ↑t := fun {v} m => inside v m
  rw [card_eq_sum_card_fiberwise maps]
  apply sum_le_sum
  intro i _
  let F := H.filter fun x => x.1 = i
  have sub : F ⊆ univ.image (fun j : Fin (mass i) => (⟨i, j⟩ : Computer)) := by
    rintro ⟨k, j⟩ h
    have e : k = i := (mem_filter.mp h).2
    subst k
    exact mem_image.mpr ⟨j, mem_univ _, rfl⟩
  exact (card_le_card sub).trans (card_image_le.trans (by simp))

/-- Against a winning strategy, an invariant preserved by a reply to every move
must allow a position in which the target has been met. -/
private lemma ceiling {k bound : ℕ}
    (I : Finset Computer → Finset Computer → Prop)
    (limit : ∀ H A, I H A → #H ≤ bound)
    (reply : ∀ H A U, I H A → Turn hex H A U → ∃ W, Turn hex A U W ∧ I U W)
    {H A} (win : Wins hex k H A) (h : I H A) : k ≤ bound := by
  induction win with
  | reached enough => exact enough.trans (limit _ _ h)
  | play U step _ ih =>
    obtain ⟨W, t, inv⟩ := reply _ _ U h step
    exact ih W t inv

private lemma trapLeaf {k} (v : Computer) (hv : v ≠ hub v.1)
    (win : Wins hex k {v} {hub v.1}) : k ≤ 671 := by
  let I := fun H A : Finset Computer => H = {v} ∧ hub v.1 ∈ A
  refine ceiling I ?_ ?_ win ⟨rfl, mem_singleton_self _⟩
  · rintro _ A ⟨rfl, _⟩
    simp
  · rintro _ A U ⟨rfl, ha⟩ (⟨u, ⟨_, ua, p⟩, _⟩ | ⟨rfl, _⟩)
    · obtain ⟨x, hx, e⟩ := p.resolve_left (singleton_ne_empty _)
      obtain rfl := mem_singleton.mp hx
      exact (ua ((leaf hv e).symm ▸ ha)).elim
    · obtain ⟨W, t⟩ := someTurn hex A {v}
      exact ⟨W, t, rfl, t.contains ha⟩

private lemma trapRim {k} {t : Finset (Fin 6)} {f : Fin 6 → Fin 6}
    (mirror : Mirror t f) (i : Fin 6) (hi : i ∈ t)
    (win : Wins hex k {hub i} {hub (f i)}) : k ≤ 671 := by
  let I := fun H A : Finset Computer =>
    H.Nonempty ∧ ∀ v ∈ H, v.1 ∈ t ∧ hub (f v.1) ∈ A
  refine ceiling I (fun _ _ h => (capacity (fun v m => (h.2 v m).1)).trans mirror.small)
    ?_ win ⟨singleton_nonempty _, ?_⟩
  · rintro H A U ⟨ne, inv⟩ (⟨v, hv, rfl⟩ | ⟨rfl, _⟩)
    · obtain ⟨u, hu, e⟩ := hv.2.2.resolve_left ne.ne_empty
      obtain ⟨ut, ua⟩ := inv u hu
      have vt : v.1 ∈ t := by
        rcases e with ⟨_, cv, near⟩ | ⟨same, _⟩
        · by_contra no
          have eq := cv.trans (congrArg hub (mirror.boundary _ ut _ near no))
          exact hv.2.1 (eq.symm ▸ ua)
        · exact same ▸ ut
      have response : ∃ W, Turn hex A (insert v H) W ∧ hub (f v.1) ∈ W := by
        by_cases taken : hub (f v.1) ∈ A
        · obtain ⟨W, step⟩ := someTurn hex A (insert v H)
          exact ⟨W, step, step.contains taken⟩
        have outside := mirror.across _ vt
        have free : hub (f v.1) ∉ insert v H := by
          intro m
          rcases mem_insert.mp m with eq | old
          · exact outside ((show f v.1 = v.1 from congrArg Sigma.fst eq).symm ▸ vt)
          · exact outside (inv _ old).1
        have near : Near u.1 v.1 := by
          rcases e with h | ⟨eq, _⟩
          · exact h.2.2
          exact (taken (eq ▸ ua)).elim
        have legal : Legal hex A (insert v H) (hub (f v.1)) :=
          ⟨taken, free, .inr ⟨_, ua, (rim _ _).mpr (mirror.reflect _ ut _ vt near)⟩⟩
        exact ⟨_, .inl ⟨_, legal, rfl⟩, mem_insert_self _ _⟩
      obtain ⟨W, step, mem⟩ := response
      refine ⟨W, step, insert_nonempty _ _, fun x hx => ?_⟩
      rcases mem_insert.mp hx with rfl | m
      · exact ⟨vt, mem⟩
      · exact ⟨(inv _ m).1, step.contains (inv _ m).2⟩
    · obtain ⟨W, step⟩ := someTurn hex A U
      exact ⟨W, step, ne, fun x m => ⟨(inv x m).1, step.contains (inv x m).2⟩⟩
  · intro v hv
    obtain rfl := mem_singleton.mp hv
    exact ⟨hi, mem_singleton_self _⟩

private lemma upper {k} (guarantee : Guarantee k) : k ≤ 671 := by
  have win := guarantee Computer hex population connectedHex
  cases win with
  | reached hk => simp at hk; omega
  | play U step reply =>
    rcases step with ⟨v, _, rfl⟩ | ⟨_, none⟩
    · have first (w : Computer) (ne : w ≠ v) : Wins hex k {v} {w} :=
        reply _ (.inl ⟨w, ⟨by simp, by simp [ne], .inl rfl⟩, rfl⟩)
      by_cases core : v = hub v.1
      · obtain ⟨t, f, m, mirror⟩ := mirrors v.1
        have ne : hub (f v.1) ≠ v := by
          intro eq
          exact mirror.across _ m ((show f v.1 = v.1 from congrArg Sigma.fst eq).symm ▸ m)
        have h := first _ ne
        exact trapRim mirror _ m (by rwa [← core])
      · exact trapLeaf v core (first _ (Ne.symm core))
    · exact (none (hub 0) ⟨by simp, by simp, .inl rfl⟩).elim

public theorem solution : Guarantee 671 ∧ ∀ k, Guarantee k → k ≤ 671 :=
  ⟨lower, fun _ => upper⟩

end Bariz.Turkey.MO2008.P6
