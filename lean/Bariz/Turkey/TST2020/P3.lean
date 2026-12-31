module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Bounds.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Turkey Team Selection Test 2020, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2032830p14336388)

## Restatement

There are $66$ dwarfs who own $111$ hats in $66$ colours. At each
festival, each dwarf wears one of their own hats, with no two dwarfs
wearing the same colour. Any two festivals differ in the colour worn
by at least one dwarf. Find the maximum possible number of festivals.

## Solution

**Answer.** $2^{22}$.

Join a dwarf to a colour if the dwarf owns a hat of that colour. Each
festival gives a perfect matching in this bipartite graph.

We claim that if each part has $n$ vertices and there are $e$ edges,
there are at most $2^{\lfloor(e-n)/2\rfloor}$ perfect matchings.
We induct on $n$, the case $n=0$ being clear. We may suppose there is
at least one perfect matching.

Take a vertex of minimum degree $d$. There are $d$ choices for the
edge through it. Once we choose one, delete its two endpoints. We
lose at least $2d-1$ edges since both endpoints have degree at least
$d$. By induction the number of matchings is at most
$$
d\cdot2^{\lfloor(e-n)/2\rfloor-(d-1)}
\le2^{\lfloor(e-n)/2\rfloor},
$$
since $d\le2^{d-1}$. This proves the claim. Taking $n=66$ and $e\le111$
gives our bound.

For equality give each dwarf a hat of their own colour, all distinct.
Form $22$ disjoint pairs of dwarfs and give each member an extra hat
of their partner's colour. This uses $110$ hats. Give one of the remaining
dwarfs one extra hat of another colour. Each pair can swap colours
independently, giving $2^{22}$ festivals. $\square$
-/

namespace Bariz.Turkey.TST2020.P3

open Finset

/-- An edge (d,c) represents a hat of colour c owned by dwarf d.
The two copies of V label the dwarfs and the colours. -/
public abbrev Hats (V : Type) := Finset (V × V)

variable {V : Type} [DecidableEq V]

@[expose] public def side (b : Bool) (e : V × V) : V := if b then e.1 else e.2

/-- A matching with one edge for each dwarf and each colour. -/
@[expose] public def Festival (G M : Hats V) : Prop :=
  M ⊆ G ∧ ∀ (b : Bool) (v : V), ∃! e, e ∈ M ∧ side b e = v

/-- Repeated copies of the same hat do not change the choice of colours. -/
@[expose] public def Possible (n hats k : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (G : Hats V) (S : Finset (Hats V)),
    Fintype.card V = n ∧ G.card ≤ hats ∧ S.card = k ∧ ∀ M ∈ S, Festival G M

/-- After deleting vertices, only vertices still incident to an edge matter. -/
private def Matching (G M : Hats V) : Prop :=
  M ⊆ G ∧ ∀ (b : Bool) (f : V × V), f ∈ G → ∃! e, e ∈ M ∧ side b e = side b f

variable {G M : Hats V} {e : V × V}

private def star (G : Hats V) (b : Bool) (v : V) :=
  G.filter fun e => side b e = v

private def cut (G : Hats V) (e : V × V) :=
  G \ (star G true e.1 ∪ star G false e.2)

private lemma in_cut {f : V × V} :
    f ∈ cut G e ↔ f ∈ G ∧ f.1 ≠ e.1 ∧ f.2 ≠ e.2 := by
  simp only [cut, mem_sdiff, mem_union, star, mem_filter, side, Bool.false_eq_true, ↓reduceIte]
  tauto

private lemma count_cut (he : e ∈ G) :
    (cut G e).card + (star G true e.1).card + (star G false e.2).card = G.card + 1 := by
  have inter : star G true e.1 ∩ star G false e.2 = {e} := by
    ext f
    simp only [star, mem_inter, mem_filter, side, Bool.false_eq_true, ↓reduceIte, mem_singleton]
    constructor
    · exact fun h => Prod.ext h.1.2 h.2.2
    · rintro rfl
      exact ⟨⟨he, rfl⟩, ⟨he, rfl⟩⟩
  have union := card_union_add_card_inter (star G true e.1) (star G false e.2)
  rw [inter, card_singleton] at union
  have sub : star G true e.1 ∪ star G false e.2 ⊆ G :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have rem := card_sdiff_add_card_eq_card sub
  unfold cut
  omega

private lemma remove (h : Matching G M) (he : e ∈ M) :
    Matching (cut G e) (M.erase e) := by
  constructor
  · intro f hf
    obtain ⟨ne, fm⟩ := mem_erase.mp hf
    have different (b : Bool) : side b f ≠ side b e := fun eq =>
      ne ((h.2 b e (h.1 he)).unique ⟨fm, eq⟩ ⟨he, rfl⟩)
    exact in_cut.mpr ⟨h.1 fm, different true, different false⟩
  · intro b f hf
    obtain ⟨fg, left, right⟩ := in_cut.mp hf
    obtain ⟨g, ⟨gm, same⟩, unique⟩ := h.2 b f fg
    have ne : g ≠ e := by
      intro eq
      subst g
      cases b
      · exact right same.symm
      · exact left same.symm
    exact ⟨g, ⟨mem_erase.mpr ⟨ne, gm⟩, same⟩,
      fun x hx => unique x ⟨(mem_erase.mp hx.1).2, hx.2⟩⟩

omit [DecidableEq V] in
private lemma bound [Finite V] (n : ℕ) (G : Hats V) (S : Finset (Hats V))
    (h : ∀ M ∈ S, Matching G M ∧ M.card = n) :
    S.card ≤ 2 ^ ((G.card - n) / 2) := by
  classical
  let _ := Fintype.ofFinite V
  induction n generalizing G S with
  | zero =>
    have small : S.card ≤ 1 := by
      apply card_le_one.mpr
      intro M hm N hn
      rw [card_eq_zero.mp (h _ hm).2, card_eq_zero.mp (h _ hn).2]
    exact small.trans (Nat.two_pow_pos _)
  | succ n ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨M, hm⟩
    · simp
    obtain ⟨matchM, size⟩ := h M hm
    obtain ⟨a, ha⟩ := card_pos.mp (show 0 < M.card by omega)
    -- Find a vertex of minimum positive degree.
    let vertices := (univ : Finset (Bool × V)).filter fun v => (star G v.1 v.2).Nonempty
    have active (b : Bool) (e : V × V) (he : e ∈ G) : (b, side b e) ∈ vertices :=
      mem_filter.mpr ⟨mem_univ _, e, mem_filter.mpr ⟨he, rfl⟩⟩
    obtain ⟨⟨b, v⟩, hv, least⟩ := vertices.exists_min_image (fun v => (star G v.1 v.2).card)
      ⟨_, active true a (matchM.1 ha)⟩
    let T := star G b v
    have nonempty : T.Nonempty := (mem_filter.mp hv).2
    -- Among the d incident edges choose one used most often.
    let uses (e : V × V) := S.filter fun M => e ∈ M
    obtain ⟨e, he, best⟩ := T.exists_max_image (fun e => (uses e).card) nonempty
    have total : S.card ≤ T.card * (uses e).card := by
      have sub : S ⊆ T.biUnion uses := by
        intro N hn
        obtain ⟨f, ⟨hf, same⟩, _⟩ := (h N hn).1.2 b e (mem_filter.mp he).1
        exact mem_biUnion.mpr ⟨f, mem_filter.mpr ⟨(h N hn).1.1 hf,
          same.trans (mem_filter.mp he).2⟩, mem_filter.mpr ⟨hn, hf⟩⟩
      refine ((card_le_card sub).trans card_biUnion_le).trans ?_
      simpa using sum_le_sum (s := T) best
    have eg : e ∈ G := (mem_filter.mp he).1
    have l : T.card ≤ (star G true e.1).card := least _ (active true e eg)
    have r : T.card ≤ (star G false e.2).card := least _ (active false e eg)
    have edges := count_cut eg
    let smaller := (uses e).image fun M => M.erase e
    have inj : Set.InjOn (fun M : Hats V => M.erase e) ↑(uses e) := by
      intro A ha B hb eq
      exact (insert_erase (mem_filter.mp ha).2).symm.trans
        ((congrArg (insert e) eq).trans (insert_erase (mem_filter.mp hb).2))
    have count : smaller.card = (uses e).card := card_image_of_injOn inj
    have good (N : Hats V) (hN : N ∈ smaller) : Matching (cut G e) N ∧ N.card = n := by
      obtain ⟨A, hA, rfl⟩ := mem_image.mp hN
      obtain ⟨hAS, ea⟩ := mem_filter.mp hA
      exact ⟨remove (h A hAS).1 ea, by rw [card_erase_of_mem ea, (h A hAS).2]; omega⟩
    have sizeBound := ih (cut G e) smaller good
    rw [count] at sizeBound
    have enough : n ≤ (cut G e).card := by
      have positive : 0 < (uses e).card := by
        by_contra! bad
        have := card_pos.mpr (show S.Nonempty from ⟨M, hm⟩)
        rw [Nat.eq_zero_of_le_zero bad, mul_zero] at total
        omega
      obtain ⟨N, hN⟩ := card_pos.mp (show 0 < smaller.card by omega)
      rw [← (good N hN).2]
      exact card_le_card (good N hN).1.1
    have degree : T.card ≤ 2 ^ (T.card - 1) := by
      have := Nat.lt_two_pow_self (n := T.card - 1)
      omega
    refine (total.trans (Nat.mul_le_mul degree sizeBound)).trans ?_
    have pos := card_pos.mpr nonempty
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

omit [DecidableEq V] in
/-- In a festival every dwarf wears exactly one hat. -/
private lemma size [Fintype V] (h : Festival G M) : M.card = Fintype.card V := by
  classical
  have eq : M.image (side true) = univ := by
    ext v
    obtain ⟨e, ⟨he, eq⟩, _⟩ := h.2 true v
    exact iff_of_true (mem_image.mpr ⟨e, he, eq⟩) (mem_univ v)
  have inj : Set.InjOn (side (V := V) true) (M : Set (V × V)) := by
    intro e he f hf same
    exact (h.2 true (side true f)).unique ⟨he, same⟩ ⟨hf, rfl⟩
  rw [← card_image_of_injOn inj, eq, card_univ]

/-- The general bound for n dwarfs and h hats. -/
public theorem upper {n h k : ℕ} (p : Possible n h k) : k ≤ 2 ^ ((h - n) / 2) := by
  obtain ⟨V, inst, G, S, rfl, le, rfl, festivals⟩ := p
  have good (M : Hats V) (hm : M ∈ S) : Matching G M ∧ M.card = Fintype.card V := by
    have f := festivals M hm
    exact ⟨⟨f.1, fun b e _ => f.2 b (side b e)⟩, size f⟩
  exact (bound _ G S good).trans (Nat.pow_le_pow_right (by decide) (by omega))

/- Of the 66 dwarfs, group 44 into pairs and leave 22 single. -/
private abbrev Dwarf := (Fin 22 × Bool) ⊕ Fin 22

private def own := (univ : Finset Dwarf).image fun d => (d, d)

private def partner (p : Fin 22 × Bool) : Dwarf × Dwarf :=
  (.inl p, .inl (p.1, !p.2))

private def extra : Dwarf × Dwarf := (.inr 0, .inr 1)

private def hats : Hats Dwarf := insert extra (own ∪ univ.image partner)

private lemma number : hats.card = 111 := by
  have sep : Disjoint own (univ.image partner) := by
    apply disjoint_left.mpr
    intro e h g
    obtain ⟨d, _, rfl⟩ := mem_image.mp h
    obtain ⟨⟨i, b⟩, _, bad⟩ := mem_image.mp g
    obtain ⟨rfl, eq⟩ := Prod.mk.inj bad
    cases b <;> simp at eq
  have fresh : extra ∉ own ∪ univ.image partner := by
    simp [own, partner, extra]
  have ownInj : Function.Injective (fun d : Dwarf => (d, d)) :=
    fun _ _ eq => congrArg Prod.fst eq
  have pairInj : Function.Injective partner :=
    fun _ _ eq => Sum.inl.inj (congrArg Prod.fst eq)
  rw [hats, card_insert_of_notMem fresh, card_union_of_disjoint sep, own,
    card_image_of_injective _ ownInj, card_image_of_injective _ pairInj]
  simp [Dwarf, Fintype.card_sum, Fintype.card_prod]

private def wear (A : Finset (Fin 22)) : Dwarf → Dwarf
  | .inl (i, b) => if i ∈ A then .inl (i, !b) else .inl (i, b)
  | .inr i => .inr i

private def party (A : Finset (Fin 22)) : Hats Dwarf :=
  (univ : Finset Dwarf).image fun d => (d, wear A d)

private lemma swap_twice (A : Finset (Fin 22)) (d : Dwarf) : wear A (wear A d) = d := by
  rcases d with ⟨i, b⟩ | i
  · by_cases h : i ∈ A <;> simp [wear, h]
  · rfl

private lemma festival (A : Finset (Fin 22)) : Festival hats (party A) := by
  have chosen (d : Dwarf) : (d, wear A d) ∈ party A :=
    mem_image.mpr ⟨d, mem_univ _, rfl⟩
  constructor
  · intro e he
    obtain ⟨d, _, rfl⟩ := mem_image.mp he
    apply mem_insert_of_mem
    rcases d with ⟨i, b⟩ | i
    · by_cases h : i ∈ A
      · exact mem_union_right _ (mem_image.mpr ⟨(i, b), mem_univ _, by simp [partner, wear, h]⟩)
      · exact mem_union_left _ (mem_image.mpr ⟨.inl (i, b), mem_univ _, by simp [wear, h]⟩)
    · exact mem_union_left _ (mem_image.mpr ⟨_, mem_univ _, rfl⟩)
  · intro b v
    cases b
    · refine ⟨_, ⟨chosen (wear A v), swap_twice A v⟩, ?_⟩
      rintro e ⟨he, eq⟩
      obtain ⟨d, _, rfl⟩ := mem_image.mp he
      change wear A d = v at eq
      rw [← eq, swap_twice]
    · refine ⟨_, ⟨chosen v, rfl⟩, ?_⟩
      rintro e ⟨he, eq⟩
      obtain ⟨d, _, rfl⟩ := mem_image.mp he
      change d = v at eq
      rw [eq]

private lemma distinct : Function.Injective party := by
  intro A B eq
  ext i
  let d : Dwarf := .inl (i, false)
  have chosen : (d, wear A d) ∈ party A := mem_image.mpr ⟨d, mem_univ _, rfl⟩
  rw [eq] at chosen
  obtain ⟨x, _, h⟩ := mem_image.mp chosen
  obtain ⟨rfl, same⟩ := Prod.mk.inj h
  by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> simp_all [wear, d]

public theorem solution : IsGreatest {k | Possible 66 111 k} (2 ^ 22) := by
  constructor
  · refine ⟨Dwarf, inferInstance, hats, univ.powerset.image party, ?_, number.le, ?_, ?_⟩
    · simp [Dwarf, Fintype.card_sum, Fintype.card_prod]
    · rw [card_image_of_injective _ distinct, card_powerset, card_univ, Fintype.card_fin]
    · intro M hm
      obtain ⟨A, _, rfl⟩ := mem_image.mp hm
      exact festival A
  · exact fun _ p => upper p

end Bariz.Turkey.TST2020.P3
