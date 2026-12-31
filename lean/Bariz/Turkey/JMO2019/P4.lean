module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Logic.Function.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Choose
import Mathlib.Data.List.Count
import Mathlib.Logic.Function.Defs

/-!
# Turkey Junior Mathematical Olympiad 2019, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1974298p13695139)

## Restatement

There are $27$ cardboard boxes and $27$ plastic boxes containing
coloured balls. Initially no two boxes of the same type share a colour,
and any two boxes of different types share at least one colour. In a
move we choose two balls of the same colour, one in a cardboard box and
one in a plastic box, and repaint them both in any other colour
of our choice. Find the least $n$ such that,
whatever the initial arrangement, we can ensure in at most $n$ moves
that every box contains two balls of the same colour.

## Solution

**Answer.** $41$.

For each cardboard box $C_i$ and plastic box $P_j$, reserve one ball
in each of a shared colour. These reservations use distinct balls since
no two boxes of the same type share a colour.

Partition the indices into twelve pairs and one triple. In each group
use the reservations for $(C_i,P_i)$ and $(C_i,P_{i+1})$, taking the
successor cyclically in the group. Thus each box has two reserved balls
in these pairs. Leave one pair unchanged and repaint all the others
in its colour. This takes $12\cdot3+5=41$ moves.

For the lower bound, let colour $(i, j)$ occur just once in $C_i$ and
once in $P_j$, with no other balls. Label any unused colours by pairs
with second coordinate greater than $27$. Suppose $k$ cardboard boxes
are used just once. Each other cardboard box is used at least twice, so
there are at least $54-k$ moves.

When $C_i$ is used just once, its new colour must still have first
coordinate $i$ for it to contain a pair. Thus in this move the ball
in the plastic box keeps its first coordinate too. Initially all the
first coordinates in each plastic box are different. So every plastic
box must be used in a move with a cardboard box used more than once.
This gives at least $27+k$ moves in total.

Adding the two bounds gives at least $81/2$ moves, as desired. $\square$
-/

namespace Bariz.Turkey.JMO2019.P4

open Finset Function

public abbrev Index := Fin 27

/-- X i and Y j index the balls in the respective boxes. α is the colour type. -/
public structure State (X Y : Index → Type) (α : Type) where
  card : ∀ i, X i → α
  plastic : ∀ j, Y j → α

variable {X Y : Index → Type} {α : Type}

@[expose] public def Initial (s : State X Y α) : Prop :=
  (∀ i j (a : X i) (b : X j), s.card i a = s.card j b → i = j) ∧
  (∀ i j (a : Y i) (b : Y j), s.plastic i a = s.plastic j b → i = j) ∧
  ∀ i j, ∃ a b, s.card i a = s.plastic j b

@[expose] public def Done (s : State X Y α) : Prop :=
  (∀ i, ¬Injective (s.card i)) ∧ (∀ j, ¬Injective (s.plastic j))

variable [∀ i, DecidableEq (X i)] [∀ j, DecidableEq (Y j)]

@[expose] public def paint (s : State X Y α) (i j : Index) (a : X i) (b : Y j) (z : α) :
    State X Y α :=
  ⟨update s.card i (update (s.card i) a z), update s.plastic j (update (s.plastic j) b z)⟩

/-- Record the pair of boxes used in each move, most recent first. -/
public inductive Play (s : State X Y α) : List (Index × Index) → State X Y α → Prop where
  | start : Play s [] s
  | step {L t} (prev : Play s L t) (i j : Index) (a : X i) (b : Y j) (z : α)
      (same : t.card i a = t.plastic j b) (different : t.card i a ≠ z) :
      Play s ((i, j) :: L) (paint t i j a b z)

@[expose] public def Enough (m : ℕ) : Prop :=
  ∀ (X Y : Index → Type) (α : Type) [∀ i, DecidableEq (X i)] [∀ j, DecidableEq (Y j)]
    (s : State X Y α), Initial s → ∃ L t, Play s L t ∧ Done t ∧ L.length ≤ m

/- The second coordinate is unbounded, allowing arbitrarily many new colours. -/

private abbrev Grid := State (fun _ => Index) (fun _ => Index) (Index × ℕ)

private def start : Grid := ⟨fun i j => (i, j.val), fun j i => (i, j.val)⟩

private lemma grid_ok : Initial start := by
  refine ⟨fun _ _ _ _ eq => congrArg Prod.fst eq,
    fun _ _ _ _ eq => Fin.ext (congrArg Prod.snd eq), ?_⟩
  exact fun i j => ⟨j, i, rfl⟩

private def hits (L : List (Index × Index)) (i : Index) := (L.map Prod.fst).count i

private lemma hits_cons (L : List (Index × Index)) (i j u : Index) :
    hits ((i, j) :: L) u = hits L u + if i = u then 1 else 0 := by
  simp [hits, List.count_cons]

private lemma untouched {L : List (Index × Index)} {s : Grid} (p : Play start L s)
    {u : Index} (zero : hits L u = 0) : s.card u = fun j => (u, j.val) := by
  induction p with
  | start => rfl
  | @step L s p i j a b z same diff ih =>
    rw [hits_cons] at zero
    have ne : u ≠ i := by rintro rfl; simp at zero
    have old : hits L u = 0 := by omega
    simpa only [paint, update_of_ne ne] using ih old

/-- If a cardboard box used just once has a pair, the new colour
must still have that box's number as its first coordinate. -/
private lemma own_colour (i a : Index) (z : Index × ℕ)
    (dup : ¬Injective (update (fun j : Index => (i, j.val)) a z)) : z.1 = i := by
  by_contra ne
  apply dup
  intro u v eq
  by_cases ua : u = a <;> by_cases va : v = a
  · exact ua.trans va.symm
  · rw [ua, update_self, update_of_ne va] at eq
    exact (ne (congrArg Prod.fst eq)).elim
  · rw [va, update_self, update_of_ne ua] at eq
    exact (ne (congrArg Prod.fst eq.symm)).elim
  · rw [update_of_ne ua, update_of_ne va] at eq
    exact Fin.ext (congrArg Prod.snd eq)

/-- In a plastic box touched only by once-used cardboard boxes,
the first coordinate of each ball stays unchanged. -/
private lemma preserved {L : List (Index × Index)} {s : Grid} (p : Play start L s) (j : Index)
    (once : ∀ i, (i, j) ∈ L → hits L i = 1)
    (paired : ∀ i, (i, j) ∈ L → ¬Injective (s.card i)) :
    ∀ u, (s.plastic j u).1 = u := by
  induction p with
  | start => exact fun _ => rfl
  | @step L s p i k a b z same diff ih =>
    have fresh (v : Index) (hv : (v, j) ∈ L) : v ≠ i := by
      have pos : 0 < hits L v := by
        apply List.count_pos_iff.mpr
        exact List.mem_map.mpr ⟨(v, j), hv, rfl⟩
      have eq := once v (List.mem_cons_of_mem _ hv)
      rw [hits_cons] at eq
      split at eq <;> first | omega | exact Ne.symm (by assumption)
    have prior := ih (fun v hv => by
      have eq := once v (List.mem_cons_of_mem _ hv)
      simpa only [hits_cons, ite_eq_right (fresh v hv).symm, Nat.add_zero] using eq)
      (fun v hv => by
        have dup := paired v (List.mem_cons_of_mem _ hv)
        simpa only [paint, update_of_ne (fresh v hv)] using dup)
    intro u
    by_cases eq : j = k
    · subst k
      have only := once i (by simp)
      rw [hits_cons, ite_eq_left rfl] at only
      have row := untouched p (u := i) (by omega)
      have dup := paired i (by simp)
      simp only [paint, update_self, row] at dup
      have keep := own_colour i a z dup
      have idx : i = b := by
        rw [row] at same
        exact (congrArg Prod.fst same).trans (prior b)
      by_cases ub : u = b
      · simpa only [paint, update_self, ub] using keep.trans idx
      · simpa only [paint, update_self, update_of_ne ub] using prior u
    · simpa only [paint, update_of_ne eq] using prior u

/-- Counting the moves in any specified set of rows. -/
private lemma count_rows (L : List (Index × Index)) (f : Index → Bool) :
    (L.filter (fun p => f p.1)).length = ∑ i : Index, if f i then hits L i else 0 := by
  induction L with
  | nil => simp [hits]
  | cons a L ih =>
    rcases a with ⟨i, j⟩
    have add (u : Index) :
        (if f u then hits ((i, j) :: L) u else 0) =
        (if f u then hits L u else 0) + (if i = u then (if f i then 1 else 0) else 0) := by
      by_cases h : i = u
      · subst u
        cases f i <;> simp [hits_cons]
      · simp [hits_cons, h]
    simp_rw [add]
    rw [sum_add_distrib, ← ih]
    cases e : f i <;> simp [e]

private lemma lower {L : List (Index × Index)} {s : Grid} (p : Play start L s)
    (h : Done s) : 41 ≤ L.length := by
  let repeatRow (i : Index) := decide (hits L i ≠ 1)
  let R := L.filter (fun a => repeatRow a.1)
  have cover : (univ : Finset Index) ⊆ (R.map Prod.snd).toFinset := by
    intro j _
    by_contra missing
    have once (i : Index) (hi : (i, j) ∈ L) : hits L i = 1 := by
      by_contra bad
      apply missing
      exact List.mem_toFinset.mpr (List.mem_map.mpr
        ⟨(i, j), List.mem_filter.mpr ⟨hi, decide_eq_true bad⟩, rfl⟩)
    have keep := preserved p j once (fun i _ => h.1 i)
    apply h.2 j
    intro u v eq
    exact (keep u).symm.trans ((congrArg Prod.fst eq).trans (keep v))
  have plastic : 27 ≤ R.length := by
    have le := (card_le_card cover).trans (List.toFinset_card_le _)
    simpa [Index] using le
  have card (i : Index) : 2 + (if repeatRow i then hits L i else 0) ≤ 2 * hits L i := by
    have ne : hits L i ≠ 0 := by
      intro zero
      apply h.1 i
      rw [untouched p zero]
      exact fun _ _ e => Fin.ext (congrArg Prod.snd e)
    simp only [repeatRow, decide_eq_true_eq]
    split <;> omega
  have count := sum_le_sum (s := univ) (fun i _ => card i)
  have total : L.length = ∑ i : Index, hits L i := by
    simpa using count_rows L (fun _ => true)
  rw [sum_add_distrib, ← count_rows L repeatRow, ← mul_sum, ← total] at count
  change (∑ _ : Index, 2) + R.length ≤ 2 * L.length at count
  have size : (∑ _ : Index, 2) = 54 := by simp [Index]
  omega

/- For the construction, use the pairs {0,1}, …, {22,23} and the triple
{24,25,26}. The target colour in a group is the diagonal colour at its root. -/

private def root (i : Index) : Index :=
  ⟨if i.val < 24 then 2 * (i.val / 2) else 24, by split <;> omega⟩

private def successor (i : Index) : Index :=
  ⟨if i.val < 24 then (if i.val % 2 = 0 then i.val + 1 else i.val - 1)
   else if i.val = 26 then 24 else i.val + 1, by split_ifs <;> omega⟩

private lemma cycle : ∀ i : Index, successor i ≠ i ∧ root (successor i) = root i := by
  decide

private lemma onto : Surjective successor := by
  have inj : ∀ i j : Index, successor i = successor j → i = j := by decide
  exact Finite.surjective_of_injective (f := successor) (fun i j => inj i j)

private def jobs : Finset (Index × Index) :=
  univ.image (fun i => (i, successor i)) ∪
    (univ.filter (fun i => i ≠ root i)).image (fun i => (i, i))

private lemma job_count : jobs.card = 41 := by
  have dis : Disjoint (univ.image fun i => (i, successor i))
      ((univ.filter (fun i => i ≠ root i)).image fun i => (i, i)) := by
    refine disjoint_left.mpr ?_
    intro p hp hq
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp
    obtain ⟨j, _, eq⟩ := mem_image.mp hq
    exact (cycle i).1 ((congrArg Prod.snd eq).symm.trans (congrArg Prod.fst eq))
  have num : (univ.filter (fun i => i ≠ root i)).card = 14 := by decide
  rw [jobs, card_union_of_disjoint dis,
    card_image_of_injective _ (fun _ _ e => congrArg Prod.fst e),
    card_image_of_injective _ (fun _ _ e => congrArg Prod.fst e), num]
  simp [Index]

private def target (c : Index → Index → α) (T : Finset (Index × Index)) (i j : Index) :=
  if (i, j) ∈ T then c (root i) (root i) else c i j

private lemma diagonal (c : Index → Index → α) (i : Index) :
    target c jobs i i = c (root i) (root i) := by
  unfold target
  split
  · rfl
  · next h =>
    have eq : i = root i := by
      by_contra ne
      exact h (mem_union_right _ (mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, ne⟩, rfl⟩))
    exact congrArg₂ c eq eq

private lemma adjacent (c : Index → Index → α) (i : Index) :
    target c jobs i (successor i) = c (root i) (root i) :=
  ite_eq_left (mem_union_left _ (mem_image.mpr ⟨i, mem_univ _, rfl⟩))

/-- Execute any subset of the planned repaintings on reserved balls. -/
private lemma execute (s : State X Y α) (a : ∀ i, Index → X i) (b : ∀ j, Index → Y j)
    (ra : ∀ i, Injective (a i)) (rb : ∀ j, Injective (b j))
    (c : Index → Index → α) (ca : ∀ i j, s.card i (a i j) = c i j)
    (cb : ∀ i j, s.plastic j (b j i) = c i j)
    (diff : ∀ i j, (i, j) ∈ jobs → c i j ≠ c (root i) (root i))
    (T : Finset (Index × Index)) (sub : T ⊆ jobs) :
    ∃ L t, Play s L t ∧ L.length = T.card ∧
      (∀ i j, t.card i (a i j) = target c T i j) ∧
      ∀ i j, t.plastic j (b j i) = target c T i j := by
  induction T using Finset.induction_on with
  | empty => exact ⟨[], s, .start, rfl, by simpa [target] using ca, by simpa [target] using cb⟩
  | @insert e T fresh ih =>
    rcases e with ⟨i,j⟩
    obtain ⟨L, t, p, len, card, plastic⟩ := ih ((subset_insert _ _).trans sub)
    have left := card i j
    have right := plastic i j
    rw [target, ite_eq_right fresh] at left right
    have ne := diff i j (sub (mem_insert_self ..))
    refine ⟨_, _, p.step i j (a i j) (b j i) (c (root i) (root i)) (left.trans right.symm)
      (left.trans_ne ne), ?_, ?_, ?_⟩
    · rw [List.length_cons, len, card_insert_of_notMem fresh]
    · intro u v
      by_cases e : u = i
      · subst u
        by_cases d : v = j
        · subst v
          simp [paint, target]
        · simp only [paint, update_self, update_of_ne ((ra i).ne d), card]
          simp [target, d]
      · simp only [paint, update_of_ne e, card]
        simp [target, e]
    · intro u v
      by_cases e : v = j
      · subst v
        by_cases d : u = i
        · subst u
          simp [paint, target]
        · simp only [paint, update_self, update_of_ne ((rb j).ne d), plastic]
          simp [target, d]
      · simp only [paint, update_of_ne e, plastic]
        simp [target, e]

private lemma upper : Enough 41 := by
  intro X Y α dx dy s h
  obtain ⟨hc, hp, shared⟩ := h
  choose a pair eq using shared
  let b (j i : Index) := pair i j
  let c (i j : Index) := s.card i (a i j)
  have ra (i : Index) : Injective (a i) := by
    intro u v e
    exact hp u v _ _ ((eq i u).symm.trans ((congrArg (s.card i) e).trans (eq i v)))
  have rb (j : Index) : Injective (b j) := by
    intro u v e
    exact hc u v _ _ ((eq u j).trans ((congrArg (s.plastic j) e).trans (eq v j).symm))
  have diff (i j : Index) (job : (i, j) ∈ jobs) : c i j ≠ c (root i) (root i) := by
    intro bad
    have one : i = root i := hc _ _ _ _ bad
    have two : j = root i := hp _ _ _ _ ((eq i j).symm.trans (bad.trans (eq _ _)))
    rcases mem_union.mp job with off | diag
    · obtain ⟨k, _, same⟩ := mem_image.mp off
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
      exact (cycle _).1 (two.trans one.symm)
    · obtain ⟨k, hk, same⟩ := mem_image.mp diag
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
      exact (mem_filter.mp hk).2 one
  obtain ⟨L, t, p, len, card, plastic⟩ := execute s a b ra rb c (fun _ _ => rfl)
    (fun i j => (eq i j).symm) diff jobs Subset.rfl
  refine ⟨L, t, p, ⟨?_, ?_⟩, len.trans_le job_count.le⟩
  · intro i inj
    apply (cycle i).1
    apply ra i
    apply inj
    rw [card, card, diagonal, adjacent]
  · intro j inj
    obtain ⟨i, rfl⟩ := onto j
    apply (cycle i).1
    apply rb (successor i)
    apply inj
    rw [plastic, plastic, diagonal, adjacent, (cycle i).2]

public theorem solution : IsLeast {m | Enough m} 41 := by
  refine ⟨upper, ?_⟩
  intro m h
  obtain ⟨L, t, p, done, le⟩ := h _ _ _ start grid_ok
  exact (lower p done).trans le

end Bariz.Turkey.JMO2019.P4
