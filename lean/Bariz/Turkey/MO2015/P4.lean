module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Logic.Relation
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Max

/-!
# Turkey Mathematical Olympiad 2015, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1173781p5650342)

## Restatement

An exhibition displays $2015$ paintings. Visitors write some pairs of paintings
on a board. For each of several listed pairs, an artist marks one painting as
better than the other. The assistant can then compare two paintings in a
listed pair whenever the artist's comparisons give a chain
$A_1>A_2>\cdots>A_m$ from one to the other.

Find the least $k$ such that for every choice of listed pairs, the artist can
make at most $k$ comparisons and enable the assistant to compare every
remaining listed pair.

## Solution

**Answer.** $2014$.

Take one painting and list just its pairs with the other $2014$ paintings.
Every comparison is necessary, since omitting one would leave a painting
out of all the artist's comparisons.

For the upper bound, call paintings neighbours if their pair is listed.
Visit one painting to start. Call a visited painting active if it still has
an unvisited neighbour. We maintain two conditions. All listed pairs among
visited paintings can be compared, and any two active paintings can be
compared by a chain, even if their pair is not listed.

If there are active paintings, take the most recently visited one $A$, visit
one of its unvisited neighbours $B$, and mark $A$ better than $B$.
Every comparison points from an earlier visit to a later visit. Thus every
other active painting has a chain to $A$, hence to $B$. This covers all
previously visited neighbours of $B$, and the only possible new active
painting is $B$. Both conditions are preserved.

If no painting is active, simply visit any unvisited painting. It has no
visited neighbour, so both conditions still hold. Continuing in this way,
the artist makes at most one comparison per visit after the first.
This proves the bound. $\square$
-/

namespace Bariz.Turkey.MO2015.P4

open Finset Relation

variable {V : Type}

@[expose] public def Chain (R : Finset (V × V)) : V → V → Prop :=
  ReflTransGen fun x y => (x, y) ∈ R

@[expose] public def Compared (R : Finset (V × V)) (x y : V) : Prop :=
  Chain R x y ∨ Chain R y x

/-- A comparison may orient only a listed pair, and never both ways. -/
@[expose] public def Enough (E : V → V → Prop) (R : Finset (V × V)) : Prop :=
  (∀ x y, (x, y) ∈ R → E x y ∧ (y, x) ∉ R) ∧
  ∀ x y, E x y → Compared R x y

@[expose] public def Guaranteed (n k : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V], Fintype.card V = n →
    ∀ E : V → V → Prop, (∀ x, ¬ E x x) → (∀ x y, E x y → E y x) →
      ∃ R : Finset (V × V), R.card ≤ k ∧ Enough E R

private def Active (E : V → V → Prop) (U : Finset V) (x : V) : Prop :=
  x ∈ U ∧ ∃ y ∉ U, E x y

private structure State (E : V → V → Prop) (U : Finset V) (R : Finset (V × V))
    (rank : V → ℕ) : Prop where
  cost : R.card + 1 ≤ U.card
  time : ∀ x ∈ U, rank x < U.card
  valid : ∀ x y, (x, y) ∈ R → x ∈ U ∧ y ∈ U ∧ E x y ∧ rank x < rank y
  done : ∀ x ∈ U, ∀ y ∈ U, E x y → Compared R x y
  live : ∀ x y, Active E U x → Active E U y → Compared R x y

variable {E : V → V → Prop} {U : Finset V} {R : Finset (V × V)} {rank : V → ℕ}

private lemma earlier (s : State E U R rank) {x y : V} (c : Chain R x y) :
    x = y ∨ rank x < rank y := by
  unfold Chain at c
  induction c with
  | refl => exact Or.inl rfl
  | tail _ step ih =>
    have lt := (s.valid _ _ step).2.2.2
    rcases ih with rfl | h
    · exact Or.inr lt
    · exact Or.inr (h.trans lt)

private lemma extend {T : Finset (V × V)} (le : R ⊆ T) {x y : V} (c : Chain R x y) :
    Chain T x y := ReflTransGen.mono (fun _ _ h => le h) _ _ c

private lemma lift_pair {T : Finset (V × V)} (le : R ⊆ T) {x y : V}
    (h : Compared R x y) : Compared T x y :=
  h.imp (extend le) (extend le)

/-- Add a single marked pair, or none when the next painting starts a new component. -/
private lemma next_visit (s : State E U R rank) (more : ∃ x, x ∉ U) :
    ∃ (b : V) (T : Finset (V × V)), b ∉ U ∧ R ⊆ T ∧ T.card ≤ R.card + 1 ∧
      (∀ x y, (x, y) ∈ T → (x, y) ∈ R ∨ (x ∈ U ∧ y = b ∧ E x y)) ∧
      ∀ x, Active E U x → Chain T x b := by
  classical
  by_cases active : ∃ a, Active E U a
  · obtain ⟨u, hu⟩ := active
    obtain ⟨a, ha, best⟩ := (U.filter (Active E U)).exists_max_image rank
      ⟨u, mem_filter.mpr ⟨hu.1, hu⟩⟩
    have aa := (mem_filter.mp ha).2
    obtain ⟨b, hb, e⟩ := aa.2
    let T := insert (a, b) R
    have sub : R ⊆ T := subset_insert _ _
    refine ⟨b, T, hb, sub, card_insert_le _ _, ?_, ?_⟩
    · intro x y h
      rcases mem_insert.mp h with he | old
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        exact Or.inr ⟨aa.1, rfl, e⟩
      · exact Or.inl old
    · intro x hx
      have c : Chain R x a := by
        rcases s.live x a hx aa with h | h
        · exact h
        rcases earlier s h with rfl | lt
        · exact .refl
        exact (lt.not_ge (best x (mem_filter.mpr ⟨hx.1, hx⟩))).elim
      exact ReflTransGen.tail (extend sub c) (mem_insert_self ..)
  · obtain ⟨b, hb⟩ := more
    exact ⟨b, R, hb, Subset.refl _, Nat.le_succ _, fun _ _ => Or.inl,
      fun x hx => (active ⟨x, hx⟩).elim⟩

private lemma grow (sym : ∀ x y, E x y → E y x) (s : State E U R rank)
    (more : ∃ x, x ∉ U) : ∃ U' : Finset V, U.card < U'.card ∧ ∃ T r, State E U' T r := by
  classical
  obtain ⟨b, T, hb, sub, cost, old, reach⟩ := next_visit s more
  let r (x : V) := if x = b then U.card else rank x
  have prev (x) (hx : x ∈ U) : r x = rank x := by
    have ne : x ≠ b := by rintro rfl; contradiction
    simp [r, ne]
  have here : r b = U.card := by simp [r]
  have card := card_insert_of_notMem hb
  have active (x) (hx : x ∈ U) (h : Active E (insert b U) x) : Active E U x := by
    obtain ⟨y, hy, e⟩ := h.2
    exact ⟨hx, y, fun h => hy (mem_insert_of_mem h), e⟩
  refine ⟨insert b U, by omega, T, r, ?_, ?_, ?_, ?_, ?_⟩
  · have := s.cost
    omega
  · intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · omega
    · rw [prev x hx, card]
      exact (s.time x hx).trans (Nat.lt_succ_self _)
  · intro x y he
    rcases old x y he with h | ⟨hx, rfl, e⟩
    · obtain ⟨hx, hy, e, lt⟩ := s.valid x y h
      exact ⟨mem_insert_of_mem hx, mem_insert_of_mem hy, e, by rwa [prev x hx, prev y hy]⟩
    · exact ⟨mem_insert_of_mem hx, mem_insert_self .., e,
        by rw [prev x hx, here]; exact s.time x hx⟩
  · intro x hx y hy e
    rcases mem_insert.mp hx with rfl | hx₀ <;> rcases mem_insert.mp hy with rfl | hy₀
    · exact Or.inl .refl
    · exact Or.inr (reach y ⟨hy₀, _, hb, sym _ _ e⟩)
    · exact Or.inl (reach x ⟨hx₀, _, hb, e⟩)
    · exact lift_pair sub (s.done x hx₀ y hy₀ e)
  · intro x y ax ay
    rcases mem_insert.mp ax.1 with rfl | hx <;> rcases mem_insert.mp ay.1 with rfl | hy
    · exact Or.inl .refl
    · exact Or.inr (reach y (active y hy ay))
    · exact Or.inl (reach x (active x hx ax))
    · exact lift_pair sub (s.live x y (active x hx ax) (active y hy ay))

private lemma upper [Fintype V] (v : V) (sym : ∀ x y, E x y → E y x) :
    ∃ R : Finset (V × V), R.card + 1 ≤ Fintype.card V ∧ Enough E R := by
  classical
  have start : State E {v} ∅ (fun _ => 0) := by
    constructor
    · simp
    · simp
    · simp
    · intro x hx y hy _
      obtain rfl := mem_singleton.mp hx
      obtain rfl := mem_singleton.mp hy
      exact Or.inl .refl
    · intro x y hx hy
      obtain rfl := mem_singleton.mp hx.1
      obtain rfl := mem_singleton.mp hy.1
      exact Or.inl .refl
  let sets := univ.filter fun U : Finset V => ∃ T r, State E U T r
  obtain ⟨U, hu, best⟩ := sets.exists_max_image Finset.card
    ⟨{v}, mem_filter.mpr ⟨mem_univ _, _, _, start⟩⟩
  obtain ⟨R, rank, s⟩ := (mem_filter.mp hu).2
  have all (x : V) : x ∈ U := by
    by_contra h
    obtain ⟨U', lt, ok⟩ := grow sym s ⟨x, h⟩
    exact lt.not_ge (best U' (mem_filter.mpr ⟨mem_univ _, ok⟩))
  refine ⟨R, s.cost.trans (card_le_univ _), ?_, fun x y => s.done x (all x) y (all y)⟩
  intro x y he
  obtain ⟨_, _, e, lt⟩ := s.valid x y he
  exact ⟨e, fun h => lt.asymm (s.valid y x h).2.2.2⟩

private lemma lower (m k : ℕ) (h : Guaranteed (m + 1) k) : m ≤ k := by
  classical
  let star (x y : Option (Fin m)) := x ≠ y ∧ (x = none ∨ y = none)
  obtain ⟨R, bound, ok⟩ := h (Option (Fin m)) (by simp) star
    (fun _ he => he.1 rfl) (fun _ _ he => ⟨he.1.symm, he.2.symm⟩)
  let f (i : Fin m) : Option (Fin m) × Option (Fin m) :=
    if (none, some i) ∈ R then (none, some i) else (some i, none)
  have mem (i : Fin m) : f i ∈ R := by
    dsimp [f]
    split
    · assumption
    next absent =>
      rcases ok.2 none (some i) ⟨by simp, Or.inl rfl⟩ with c | c
      · rcases ReflTransGen.cases_tail c with he | ⟨x, _, e⟩
        · cases he
        rcases (ok.1 x (some i) e).1.2 with rfl | he
        · contradiction
        · cases he
      · rcases ReflTransGen.cases_head c with he | ⟨x, e, _⟩
        · cases he
        rcases (ok.1 (some i) x e).1.2 with he | rfl
        · cases he
        · exact e
  have count := card_le_card_of_injOn (s := univ) (t := R) f (fun i _ => mem i) (by
    intro i _ j _ he
    dsimp [f] at he
    split_ifs at he <;> obtain ⟨h₁, h₂⟩ := Prod.mk.inj he <;> grind)
  simpa using count.trans bound

public theorem minimum (m : ℕ) :
    Guaranteed (m + 1) m ∧ ∀ k, Guaranteed (m + 1) k → m ≤ k := by
  refine ⟨?_, lower m⟩
  intro V _ size E _ sym
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  obtain ⟨R, cost, ok⟩ := upper (E := E) v sym
  exact ⟨R, by omega, ok⟩

public theorem solution :
    Guaranteed 2015 2014 ∧ ∀ k, Guaranteed 2015 k → 2014 ≤ k :=
  minimum 2014

end Bariz.Turkey.MO2015.P4
