module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Order.Bounds.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Turkey Mathematical Olympiad 2023, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3221908p29483150)

## Restatement

Initially the $31$ tuples
$$
(1,0,\ldots,0),\quad(0,1,\ldots,0),\quad\ldots,\quad(0,0,\ldots,1)
$$
are written on a board. In each move we choose two tuples on the board
and write down their sum, adding corresponding entries. What is the
minimum number of moves needed to obtain all $31$ tuples with one
entry equal to $0$ and all other entries equal to $1$?

## Solution

**Answer.** $87$.

We prove that the answer for $n\ge2$ coordinates is $3(n-2)$. For $n=2$
the two desired vectors are already on the board.

To go from $n$ to $n+1$, split one coordinate in two. Add the two new unit
vectors, then follow the old construction using their sum in place of the
old unit vector. Each old vector now has its split coordinate repeated.
Only the two vectors missing one of the new coordinates are still needed.
Obtain them by adding the two new unit vectors separately to the vector
missing both coordinates. Thus three extra moves suffice.

Conversely, erase the first coordinate from a successful construction in
$n+1$ dimensions. To produce the $n$ targets in the remaining coordinates,
we may skip moves producing a zero vector, a vector with no zeros, or a
vector with an entry greater than one. We may also skip moves adding the
zero vector. In particular, we skip the move producing $(0,1,\ldots,1)$.

Consider the first time a contribution from the erased coordinate enters
a nonzero vector that can still be used. This move adds a projected zero
and can be skipped. Choose a positive coordinate of the result. If this
were the only such move, every useful vector involving the erased coordinate
would be positive there as well. This is impossible since one target has
a zero there and a one in the erased coordinate. Thus at least two such
moves are skipped, in addition to the one above. This proves the lower
bound by induction. $\square$
-/

namespace Bariz.Turkey.MO2023.P4

public abbrev Vec (n : ℕ) := Fin n → ℕ

variable {n k : ℕ}

@[expose] public def unit (i : Fin n) : Vec n := fun j => if j = i then 1 else 0
@[expose] public def target (i : Fin n) : Vec n := fun j => if j = i then 0 else 1

/-- The board retains its previous entries after each move. -/
public inductive Play (n : ℕ) : ℕ → Set (Vec n) → Prop where
  | start : Play n 0 (Set.range unit)
  | add {k : ℕ} {B : Set (Vec n)} {x y : Vec n} :
    Play n k B → x ∈ B → y ∈ B → x ≠ y → Play n (k + 1) (insert (x + y) B)

@[expose] public def Wins (n k : ℕ) := ∃ B, Play n k B ∧ ∀ i, target i ∈ B

section Construction

variable {B : Set (Vec (n + 1))}

lemma Play.units {B' : Set (Vec n)} (h : Play n k B') (i : Fin n) : unit i ∈ B' := by
  induction h with
  | start => exact ⟨_, rfl⟩
  | add _ _ _ _ ih => exact Set.mem_insert_of_mem _ ih

/-- Repeat coordinate zero, placing its copy before all the old coordinates. -/
def duplicate (x : Vec (n + 1)) : Vec (n + 2) := Fin.cons (x 0) x

lemma succ_one (i : Fin (n + 1)) : i.succ = 1 ↔ i = 0 := by
  rw [← Fin.succ_zero_eq_one, Fin.succ_inj]

lemma duplicate_add (x y : Vec (n + 1)) : duplicate (x + y) = duplicate x + duplicate y := by
  funext i
  cases i using Fin.cases <;> simp [duplicate]

lemma simulate (h : Play (n + 1) k B) :
    ∃ C, Play (n + 2) (k + 1) C ∧ ∀ x ∈ B, duplicate x ∈ C := by
  induction h with
  | start =>
    have ne : unit (0 : Fin (n + 2)) ≠ unit (Fin.succ 0) := by
      intro e
      simpa [unit] using congrFun e 0
    refine ⟨_, Play.start.add ⟨_, rfl⟩ ⟨_, rfl⟩ ne, ?_⟩
    rintro _ ⟨i, rfl⟩
    by_cases hi : i = 0
    · left
      subst i
      funext j
      cases j using Fin.cases <;> simp [unit, duplicate, succ_one]
    · right
      refine ⟨i.succ, ?_⟩
      funext j
      cases j using Fin.cases <;> simp [unit, duplicate, Ne.symm hi, Ne.symm (Fin.succ_ne_zero i)]
  | @add k B x y _ hx hy ne ih =>
    obtain ⟨C, play, dup⟩ := ih
    have diff : duplicate x ≠ duplicate y := by
      intro e
      apply ne
      funext i
      simpa [duplicate] using congrFun e i.succ
    refine ⟨_, play.add (dup _ hx) (dup _ hy) diff, ?_⟩
    rintro z (rfl | hz)
    · exact Set.mem_insert_iff.mpr (Or.inl (duplicate_add x y))
    · exact Set.mem_insert_of_mem _ (dup _ hz)

lemma extend (h : Wins (n + 1) k) : Wins (n + 2) (k + 3) := by
  obtain ⟨B, hb, win⟩ := h
  obtain ⟨C, play, dup⟩ := simulate hb
  let z := duplicate (target (0 : Fin (n + 1)))
  have hz : z ∈ C := dup _ (win 0)
  have d : z ≠ unit 0 := fun e => by simpa [z, duplicate, unit, target] using congrFun e 0
  have e : z ≠ unit (Fin.succ 0) := fun eq => by
    simpa [z, duplicate, unit, target] using congrFun eq (Fin.succ 0)
  have p := play.add hz (play.units 0) d
  refine ⟨_, p.add (Set.mem_insert_of_mem _ hz) (p.units (Fin.succ 0)) e, ?_⟩
  intro i
  cases i using Fin.cases with
  | zero =>
    left
    funext j
    cases j using Fin.cases <;> simp [target, z, duplicate, unit, succ_one]
    split <;> simp
  | succ i =>
    right
    by_cases hi : i = 0
    · left
      subst i
      funext j
      cases j using Fin.cases <;> simp [target, z, duplicate, unit, succ_one]
    · right
      have eq : target i.succ = duplicate (target i) := by
        funext j
        cases j using Fin.cases <;>
          simp [target, duplicate, Ne.symm hi, Ne.symm (Fin.succ_ne_zero i)]
      rw [eq]
      exact dup _ (win i)

lemma construction (m : ℕ) : Wins (m + 2) (3 * m) := by
  induction m with
  | zero =>
    refine ⟨_, Play.start, ?_⟩
    intro i
    fin_cases i
    · exact ⟨1, by funext j; fin_cases j <;> rfl⟩
    · exact ⟨0, by funext j; fin_cases j <;> rfl⟩
  | succ m ih =>
    rw [Nat.mul_succ]
    exact extend (n := m + 1) ih

end Construction

section Projection

variable {B : Set (Vec (n + 1))} {C : Set (Vec n)} {T : Finset (Fin n)}
variable {x y : Vec (n + 1)} {l : ℕ}

def drop (x : Vec (n + 1)) : Vec n := fun i => x i.succ

/-- Retain nonzero binary vectors with a zero among the remaining coordinates. -/
def Useful (x : Vec (n + 1)) : Prop :=
  drop x ≠ 0 ∧ (∃ i, drop x i = 0) ∧ (∀ i, drop x i ≤ 1)

lemma useful_target (hn : 2 ≤ n) (i : Fin n) : Useful (target i.succ) := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨j, ne⟩ := exists_ne i
  refine ⟨fun e => ?_, ⟨i, by simp [target, drop]⟩, fun k => ?_⟩
  · simpa [target, drop, ne] using congrFun e j
  · simp [target, drop]; split <;> omega

lemma not_useful : ¬ Useful (target (0 : Fin (n + 1))) := by
  rintro ⟨_, ⟨i, h⟩, _⟩
  simp [drop, target] at h

/-- T contains a marked position for each skipped addition of a projected
zero. If a retained vector involved coordinate zero, it has a mark. -/
def Projects (B : Set (Vec (n + 1))) (C : Set (Vec n)) (T : Finset (Fin n)) : Prop :=
  ∀ z ∈ B, Useful z → drop z ∈ C ∧ (z 0 ≠ 0 → ∃ i ∈ T, drop z i ≠ 0)

lemma drop_add (x y : Vec (n + 1)) : drop (x + y) = drop x + drop y := rfl

lemma skip_zero (h : Projects B C T) (hx : x ∈ B) (hy : y ∈ B)
    (useful : Useful (x + y)) (zero : drop x = 0 ∨ drop y = 0) :
    ∃ U, Projects (insert (x + y) B) C U ∧ U.card ≤ T.card + 1 := by
  have mem : drop (x + y) ∈ C := by
    unfold Useful at useful
    rw [drop_add] at useful ⊢
    rcases zero with e | e
    · rw [e, zero_add] at useful ⊢
      exact (h _ hy useful).1
    · rw [e, add_zero] at useful ⊢
      exact (h _ hx useful).1
  obtain ⟨i, hi⟩ := Function.ne_iff.mp useful.1
  refine ⟨insert i T, ?_, Finset.card_insert_le _ _⟩
  rintro z (rfl | hz) good
  · exact ⟨mem, fun _ => ⟨i, Finset.mem_insert_self _ _, hi⟩⟩
  · refine ⟨(h z hz good).1, fun pos => ?_⟩
    obtain ⟨j, hj, e⟩ := (h z hz good).2 pos
    exact ⟨j, Finset.mem_insert_of_mem hj, e⟩

lemma keep_sum (h : Projects B C T) (play : Play n l C) (hx : x ∈ B) (hy : y ∈ B)
    (good : Useful (x + y)) (nx : drop x ≠ 0) (ny : drop y ≠ 0) :
    Play n (l + 1) (insert (drop x + drop y) C) ∧
    Projects (insert (x + y) B) (insert (drop x + drop y) C) T := by
  obtain ⟨_, ⟨i, hi⟩, small⟩ := good
  simp only [drop_add, Pi.add_apply] at hi small
  obtain ⟨mx, tx⟩ := h _ hx ⟨nx, ⟨i, by omega⟩, fun j => by have := small j; omega⟩
  obtain ⟨my, ty⟩ := h _ hy ⟨ny, ⟨i, by omega⟩, fun j => by have := small j; omega⟩
  have ne : drop x ≠ drop y := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp nx
    change drop x j ≠ 0 at hj
    intro e
    have b := small j
    rw [← e] at b
    omega
  refine ⟨play.add mx my ne, ?_⟩
  rintro z (rfl | hz) useful
  · refine ⟨Set.mem_insert _ _, ?_⟩
    rw [Pi.add_apply, drop_add]
    intro pos
    by_cases e : x 0 = 0
    · obtain ⟨j, hj, outside⟩ := ty (by omega)
      exact ⟨j, hj, by rw [Pi.add_apply]; omega⟩
    · obtain ⟨j, hj, outside⟩ := tx e
      exact ⟨j, hj, by rw [Pi.add_apply]; omega⟩
  · obtain ⟨mem, mark⟩ := h z hz useful
    exact ⟨Set.mem_insert_of_mem _ mem, mark⟩

/-- Charge one move per mark, and one more for the target missing coordinate zero. -/
lemma project (hn : 2 ≤ n) (game : Play (n + 1) k B) :
    ∃ l C T, Play n l C ∧ Projects B C T ∧ l + T.card ≤ k ∧
      (target 0 ∈ B → l + T.card + 1 ≤ k) := by
  induction game with
  | start =>
    refine ⟨0, _, ∅, Play.start, ?_, by simp, ?_⟩
    · rintro _ ⟨i, rfl⟩ h
      cases i using Fin.cases with
      | zero =>
        exact (h.1 (by funext j; simp [unit, drop])).elim
      | succ i =>
        exact ⟨⟨i, by funext j; simp [unit, drop]⟩,
          fun nz => (nz (by simp [unit, Ne.symm (Fin.succ_ne_zero i)])).elim⟩
    · rintro ⟨i, hi⟩
      have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
      obtain ⟨a, b, ne⟩ := exists_pair_ne (Fin n)
      have ha : a.succ = i := by simpa [unit, target] using congrFun hi a.succ
      have hb : b.succ = i := by simpa [unit, target] using congrFun hi b.succ
      exact (ne (Fin.succ_injective _ (ha.trans hb.symm))).elim
  | @add k B x y _ hx hy _ ih =>
    obtain ⟨l, C, T, play, proj, size, extra⟩ := ih
    by_cases good : Useful (x + y)
    · have old : target 0 ∈ insert (x + y) B → target 0 ∈ B := by
        rintro (e | e)
        · exact (not_useful (e.symm ▸ good)).elim
        · exact e
      by_cases zero : drop x = 0 ∨ drop y = 0
      · obtain ⟨U, hu, le⟩ := skip_zero proj hx hy good zero
        exact ⟨_, _, _, play, hu, by omega, fun h => by have := extra (old h); omega⟩
      · obtain ⟨p, q⟩ := keep_sum proj play hx hy good (not_or.mp zero).1 (not_or.mp zero).2
        exact ⟨_, _, _, p, q, by omega, fun h => by have := extra (old h); omega⟩
    · refine ⟨_, _, T, play, ?_, by omega, fun _ => by omega⟩
      rintro z (rfl | hz) useful
      · contradiction
      · exact proj z hz useful

lemma reduce (hn : 2 ≤ n) (win : Wins (n + 1) k) :
    ∃ l, Wins n l ∧ l + 3 ≤ k := by
  obtain ⟨B, h, goal⟩ := win
  obtain ⟨l, C, T, play, proj, _, full⟩ := project hn h
  have saved := full (goal 0)
  have witness (i : Fin n) : ∃ j ∈ T, j ≠ i := by
    have q := (proj _ (goal i.succ) (useful_target hn i)).2
    obtain ⟨j, hj, nz⟩ := q (by simp [target, Ne.symm (Fin.succ_ne_zero i)])
    exact ⟨j, hj, fun e => nz (by simp [drop, target, e])⟩
  have : NeZero n := ⟨by omega⟩
  obtain ⟨i, hi, _⟩ := witness 0
  obtain ⟨j, hj, ne⟩ := witness i
  have two := Finset.one_lt_card.mpr ⟨j, hj, i, hi, ne⟩
  refine ⟨l, ⟨C, play, fun i => ?_⟩, by omega⟩
  have eq : target i = drop (target i.succ) := by funext j; simp [drop, target]
  rw [eq]
  exact (proj _ (goal i.succ) (useful_target hn i)).1

end Projection

public theorem minimum (m : ℕ) : IsLeast {k | Wins (m + 2) k} (3 * m) := by
  refine ⟨construction m, ?_⟩
  intro k h
  induction m generalizing k with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    obtain ⟨l, w, lt⟩ := reduce (n := m + 2) (by omega) h
    have := ih (show l ∈ {k | Wins (m + 2) k} from w)
    omega

public theorem solution : IsLeast {k | Wins 31 k} 87 := minimum 29

end Bariz.Turkey.MO2023.P4
