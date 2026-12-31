module

public import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod

/-!
# Turkey JBMO Team Selection Test 2016, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1246254p6393771)

## Restatement

Two players $A$ and $B$ take turns colouring the edges of a pyramid whose base
is a $2016$-gon. On each turn a player colours one uncoloured edge using one of
$k$ colours. Edges sharing a vertex must have different colours. If $A$ starts,
what is the least $k$ for which $B$ can guarantee that all edges are coloured?

## Solution

**Answer.** $2016$.

The $2016$ edges from the apex, which we call spokes, require distinct colours.
Number the base vertices cyclically. Pair the spoke to vertex $i$ with the base
edge joining vertices $i+1$ and $i+2$. The two edges of a pair have no common
vertex.

After each move of $A$, player $B$ colours the other edge of the same pair.
If $A$ uses a new colour, $B$ uses that colour too. If $A$ uses an old colour,
$B$ uses a new one.

Indeed, after each reply every colour used so far appears on a spoke. Thus $A$
can use an old colour only on a base edge. As long as a pair remains, fewer
than $2016$ spokes are coloured, so there is a new colour available. Either
reply is legal and preserves the rule, and after $2016$ replies the pyramid
is completely coloured. $\square$

## Formalization

We use the second-player strategy of Andres, Hochstättler and Schallück,
*Note on the game chromatic index of wheels*, Section 2. The proof works
for any base polygon with at least three vertices.
-/

namespace Bariz.Turkey.JTST2016.P2

open Finset

/-- The spoke and the rim edge at the same index are partners. -/
public abbrev Edge (n : ℕ) := Bool × Fin n

public abbrev Board (n k : ℕ) := Edge n → Option (Fin k)

variable {n k : ℕ}

@[expose] public def incident (i j : Fin n) : Prop :=
  i.val = (j.val + 1) % n ∨ i.val = (j.val + 2) % n

@[expose] public def Touch (e f : Edge n) : Prop :=
  match e.1, f.1 with
  | true, true => True
  | true, false => incident e.2 f.2
  | false, true => incident f.2 e.2
  | false, false => e.2 = f.2 ∨ e.2.val = (f.2.val + 1) % n ∨ f.2.val = (e.2.val + 1) % n

@[expose] public def Proper (b : Board n k) : Prop :=
  ∀ e f c, b e = some c → b f = some c → Touch e f → e = f

@[expose] public def put (b : Board n k) (e : Edge n) (c : Fin k) : Board n k :=
  fun f => if f = e then some c else b f

@[expose] public def Move (b : Board n k) (e : Edge n) (c : Fin k) : Prop :=
  b e = none ∧ Proper (put b e c)

/-- At a nonterminal position A must be able to move, and B must have a
winning reply to every legal move. -/
@[expose] public def Wins : ℕ → Board n k → Prop
  | 0, b => ∀ e, b e ≠ none
  | t + 1, b => (∃ e c, Move b e c) ∧
      ∀ e c, Move b e c → ∃ f d, Move (put b e c) f d ∧
        Wins t (put (put b e c) f d)

private def New (b : Board n k) (c : Fin k) : Prop := ∀ e, b e ≠ some c

private def Paired (b : Board n k) : Prop :=
  (∀ a i, b (a, i) = none ↔ b (true, i) = none) ∧
  ∀ e c, b e = some c → ∃ j, b (true, j) = some c

private lemma symm {e f : Edge n} (h : Touch e f) : Touch f e := by
  rcases e with ⟨a, i⟩
  rcases f with ⟨b, j⟩
  cases a <;> cases b <;> simp_all [Touch, eq_comm, or_comm]

private lemma apart (hn : 3 ≤ n) (a : Bool) (i : Fin n) :
    ¬ Touch (a, i) (!a, i) := by
  have ne (j : ℕ) (hj : 0 < j) (lt : j < n) : i.val ≠ (i.val + j) % n := by
    by_cases b : i.val + j < n
    · rw [Nat.mod_eq_of_lt b]
      omega
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  cases a <;> simp [Touch, incident, ne 1 (by omega) (by omega), ne 2 (by omega) (by omega)]

private lemma legal {b : Board n k} (h : Proper b) {e : Edge n} {c : Fin k} (he : b e = none)
    (safe : ∀ f, Touch e f → b f ≠ some c) : Move b e c := by
  refine ⟨he, ?_⟩
  intro x y d hx hy t
  unfold put at hx hy
  split at hx <;> split at hy
  · exact ‹x = e›.trans ‹y = e›.symm
  · subst x
    exact (safe y t (by rwa [Option.some.inj hx])).elim
  · subst y
    exact (safe x (symm t) (by rwa [Option.some.inj hy])).elim
  · exact h x y d hx hy t

private lemma fresh {b : Board n n} (h : Paired b) {i : Fin n}
    (empty : b (true, i) = none) : ∃ c, New b c := by
  by_contra! no
  have used (c : Fin n) : ∃ j, b (true, j) = some c := by
    obtain ⟨e, he⟩ := not_forall.mp (no c)
    exact h.2 e c (not_not.mp he)
  choose f hf using used
  have inj : Function.Injective f := by
    intro x y e
    apply Option.some.inj
    rw [← hf, ← hf, e]
  obtain ⟨c, rfl⟩ := Finite.surjective_of_injective inj i
  rw [hf] at empty
  contradiction

private lemma needs {b : Board n k} {t : ℕ} (w : Wins t b) (h : Proper b) : n ≤ k := by
  induction t generalizing b with
  | zero =>
    rw [Wins] at w
    have filled (i : Fin n) : ∃ c, b (true, i) = some c := Option.ne_none_iff_exists'.mp (w _)
    choose f hf using filled
    have inj : Function.Injective f := by
      intro i j e
      exact congrArg Prod.snd (h (true, i) (true, j) (f j) (by rw [hf, e]) (hf j) trivial)
    simpa using Fintype.card_le_of_injective f inj
  | succ t ih =>
    obtain ⟨can, reply⟩ := w
    obtain ⟨e, c, m⟩ := can
    obtain ⟨f, d, mv, hw⟩ := reply e c m
    exact ih hw mv.2

private lemma response {b : Board n n} (hn : 3 ≤ n) (h : Paired b)
    {a : Bool} {i c : Fin n} (mv : Move b (a, i) c) :
    ∃ d, Move (put b (a, i) c) (!a, i) d ∧ Paired (put (put b (a, i) c) (!a, i) d) := by
  have empty := (h.1 a i).mp mv.1
  have spoke : a = true → New b c := by
    rintro rfl e he
    obtain ⟨j, hj⟩ := h.2 e c he
    have ne : j ≠ i := by rintro rfl; simp [empty] at hj
    have eq := mv.2 (true, i) (true, j) c (by simp [put]) (by simp [put, ne, hj]) trivial
    exact ne (congrArg Prod.snd eq.symm)
  obtain ⟨d, hd, old⟩ : ∃ d, New b d ∧ (New b c → d = c) := by
    by_cases hc : New b c
    · exact ⟨c, hc, fun _ => rfl⟩
    obtain ⟨d, hd⟩ := fresh h empty
    exact ⟨d, hd, fun h => (hc h).elim⟩
  let m := put (put b (a, i) c) (!a, i) d
  have pair (u : Bool) : m (u, i) ≠ none := by cases a <;> cases u <;> simp [m, put]
  have same (u : Bool) (j : Fin n) (ne : j ≠ i) : m (u, j) = b (u, j) := by
    simp [m, put, ne]
  refine ⟨d, legal mv.2 ?_ ?_, ?_, ?_⟩
  · have e := (h.1 (!a) i).mpr empty
    cases a <;> simp_all only [put, Bool.not_true, Bool.not_false, Prod.mk.injEq,
      Bool.false_eq_true, Bool.true_eq_false, false_and, ↓reduceIte]
  · intro f hf
    have ne : f ≠ (a, i) := fun e => apart hn a i (symm (e ▸ hf))
    simpa only [put, ite_eq_right ne] using hd f
  · intro u j
    change m (u, j) = none ↔ m (true, j) = none
    by_cases ne : j = i
    · subst j
      simp [pair]
    rw [same u j ne, same true j ne]
    exact h.1 u j
  · rintro ⟨u, j⟩ x hx
    change m (u, j) = some x at hx
    have retain (hb : b (u, j) = some x) : ∃ l, m (true, l) = some x := by
      obtain ⟨l, hl⟩ := h.2 (u, j) x hb
      have ne : l ≠ i := by rintro rfl; simp [empty] at hl
      exact ⟨l, (same true l ne).trans hl⟩
    by_cases ne : j = i
    · subst j
      cases a
      · cases u
        · have e : c = x := by simpa [m, put] using hx
          subst x
          by_cases nc : New b c
          · exact ⟨i, by simp [put, old nc]⟩
          obtain ⟨f, he⟩ := not_forall.mp nc
          obtain ⟨l, hl⟩ := h.2 f c (not_not.mp he)
          have nl : l ≠ i := by rintro rfl; simp [empty] at hl
          exact ⟨l, (same true l nl).trans hl⟩
        · exact ⟨i, hx⟩
      · have e := old (spoke rfl)
        exact ⟨i, by cases u <;> simpa [m, put, e] using hx⟩
    exact retain ((same u j ne).symm.trans hx)

private lemma strategy (hn : 3 ≤ n) (b : Board n n) (proper : Proper b) (paired : Paired b)
    (s : Finset (Fin n)) (todo : ∀ i, i ∈ s ↔ b (true, i) = none) : Wins s.card b := by
  induction s using Finset.strongInductionOn generalizing b with
  | _ S ih =>
    by_cases h0 : S = ∅
    · subst S
      rw [card_empty, Wins]
      rintro ⟨a, i⟩ e
      exact notMem_empty i ((todo i).mpr ((paired.1 a i).mp e))
    obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr h0
    have pos := card_pos.mpr (show S.Nonempty from ⟨i, hi⟩)
    rw [show S.card = S.card - 1 + 1 by omega, Wins]
    have empty := (todo i).mp hi
    obtain ⟨x, hx⟩ := fresh paired empty
    refine ⟨⟨(true, i), x, legal proper empty fun f _ => hx f⟩, ?_⟩
    rintro ⟨a, j⟩ c mv
    obtain ⟨d, md, h⟩ := response hn paired mv
    have mem := (todo j).mpr ((paired.1 a j).mp mv.1)
    refine ⟨(!a, j), d, md, ?_⟩
    rw [← card_erase_of_mem mem]
    apply ih _ (erase_ssubset mem) _ md.2 h
    intro l
    by_cases eq : l = j
    · subst l
      cases a <;> simp [put]
    · simp [put, eq, ← todo]

@[expose] public def CanFinish (n k : ℕ) : Prop :=
  Wins n (fun _ : Edge n => (none : Option (Fin k)))

public theorem minimum (n : ℕ) (hn : 3 ≤ n) :
    CanFinish n n ∧ ∀ k, CanFinish n k → n ≤ k := by
  have valid (k : ℕ) : Proper (fun _ : Edge n => (none : Option (Fin k))) := by
    simp [Proper]
  constructor
  · have h := strategy hn _ (valid n) (by simp [Paired]) univ (by simp)
    simpa only [card_univ, Fintype.card_fin, CanFinish] using h
  · intro k w
    exact needs w (valid k)

public theorem solution : CanFinish 2016 2016 ∧ ∀ k, CanFinish 2016 k → 2016 ≤ k :=
  minimum 2016 (by decide)

end Bariz.Turkey.JTST2016.P2
