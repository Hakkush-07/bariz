module

public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Order.Bounds.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Turkey Team Selection Test 2026, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3804726p37638167)

## Restatement

Aslı writes an integer in each cell of a board with $m$ rows and $n$ columns,
with no repetition within a row. Zehra and Aslı then take turns choosing a
number on the board that has not yet been chosen, starting with Zehra. Zehra
colors all cells containing her chosen number red, and Aslı colors all cells
containing hers blue.

What is the largest number of entirely blue rows Aslı can guarantee by the
time all the cells are colored?

## Solution

**Answer.** $\lfloor m/2^n\rfloor$.

**Upper bound.** Give each row with no red cell and
$b$ blue cells weight $2^b$. Other rows have weight zero. Zehra chooses a
label maximizing the total weight of the rows containing it. This weight
is lost. Whatever Aslı chooses next can gain at most that much, since
surviving rows containing her label double in weight. Thus the total never
exceeds its initial value $m$ after a complete round. A blue row is worth
$2^n$.

**Construction.** Take $n$ pairs of distinct labels. Write every possible choice of
one label
per pair as a row, repeating the whole collection $\lfloor m/2^n\rfloor$
times. Fill the remaining rows with copies of any one row. Whenever Zehra
touches a fresh pair, Aslı takes its other label. Otherwise she takes a
label from another fresh pair. She gets a blue representative of each pair,
hence at least one blue row per copy. $\square$
-/

open Finset

namespace Bariz.Turkey.TST2026.P4

variable {m n N : ℕ} {U B R : Finset ℤ} {y z : ℤ} {rows : Fin m → Finset ℤ}

/-- U is the set of unchosen labels on the board, B the blue labels.
A guarantee is established as soon as N rows are blue, since they stay blue.
Otherwise Aslı must have a response to every possible red move. -/
public inductive Force (rows : Fin m → Finset ℤ) (N : ℕ) : Finset ℤ → Finset ℤ → Prop
  | won {U B : Finset ℤ} (enough : N ≤ #{i | rows i ⊆ B}) : Force rows N U B
  | play {U B : Finset ℤ} (move : U.Nonempty)
      (reply : ℤ → ℤ) (legal : ∀ z ∈ U, reply z ∈ U.erase z)
      (next : ∀ z ∈ U, Force rows N ((U.erase z).erase (reply z)) (insert (reply z) B)) :
      Force rows N U B

@[expose] public def Possible (m n N : ℕ) : Prop :=
  ∃ rows : Fin m → Finset ℤ, (∀ i, #(rows i) = n) ∧ Force rows N (univ.biUnion rows) ∅

/-- A row already touched by red is worth zero. Every blue cell doubles
the value of a surviving row. -/
def weight (U B R : Finset ℤ) := if R ⊆ U ∪ B then 2 ^ #(R ∩ B) else 0

def stake (U B R : Finset ℤ) (x : ℤ) := if x ∈ R then weight U B R else 0

lemma change (dis : Disjoint U B) (hz : z ∈ U) (hy : y ∈ U.erase z) (R : Finset ℤ) :
    weight ((U.erase z).erase y) (insert y B) R + stake U B R z ≤
      weight U B R + stake U B R y := by
  have sub : (U.erase z).erase y ∪ insert y B ⊆ U ∪ B := by
    simp only [subset_iff, mem_union, mem_insert, mem_erase]
    grind
  by_cases red : z ∈ R
  · have dead : ¬R ⊆ (U.erase z).erase y ∪ insert y B := by
      intro h
      have := h red
      have nz := disjoint_left.mp dis hz
      simp only [mem_erase, mem_union, mem_insert] at this hy
      grind
    simp only [stake, red, weight, dead, ↓reduceIte, zero_add, Nat.le_add_right]
  have step : weight ((U.erase z).erase y) (insert y B) R ≤
      weight U B R + stake U B R y := by
    by_cases live : R ⊆ (U.erase z).erase y ∪ insert y B
    · have old := live.trans sub
      by_cases blue : y ∈ R
      · have fresh : y ∉ R ∩ B :=
          fun h => disjoint_left.mp dis (mem_erase.mp hy).2 (mem_inter.mp h).2
        simp only [stake, weight, live, old, ↓reduceIte, le_refl, blue, inter_insert_of_mem blue,
          card_insert_of_notMem fresh, pow_succ, mul_two]
      · simp only [stake, weight, live, old, ↓reduceIte, add_zero, le_refl, blue,
          inter_insert_of_notMem blue]
    · simp only [weight, live, ↓reduceIte, Nat.zero_le]
  simpa [stake, red] using step

lemma potential (width : ∀ i, #(rows i) = n) (win : Force rows N U B)
    (dis : Disjoint U B) : N * 2 ^ n ≤ ∑ i, weight U B (rows i) := by
  induction win with
  | @won U B enough =>
    calc
      _ ≤ #{i | rows i ⊆ B} * 2 ^ n := Nat.mul_le_mul_right _ enough
      _ = ∑ i, if rows i ⊆ B then 2 ^ n else 0 := by
        rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.cast_id]
      _ ≤ _ := by
        refine sum_le_sum fun i _ => ?_
        split
        · rename_i blue
          rw [weight, ite_eq_left (blue.trans subset_union_right),
            inter_eq_left.mpr blue, width]
        · exact Nat.zero_le _
  | @play U B move reply legal _ ih =>
    obtain ⟨z, hz, best⟩ := exists_max_image U (fun x => ∑ i, stake U B (rows i) x) move
    have hy := legal z hz
    have new : Disjoint ((U.erase z).erase (reply z)) (insert (reply z) B) := by
      rw [disjoint_left] at dis ⊢
      simp only [mem_erase, mem_insert]
      grind
    have inc := sum_le_sum (s := univ) fun i _ => change dis hz hy (rows i)
    rw [sum_add_distrib, sum_add_distrib] at inc
    have best' := best (reply z) (mem_erase.mp hy).2
    have bound := ih z hz new
    omega

def label (i : Fin n) (v : Bool) : ℤ := 2 * (i.val : ℤ) + if v then 1 else 0

lemma distinct {i j : Fin n} {v w : Bool} (h : label i v = label j w) :
    i = j ∧ v = w := by
  unfold label at h
  cases v <;> cases w <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;>
    first | omega | exact ⟨Fin.ext (by omega), rfl⟩

/-- All 2^n ways of taking one label from each pair occur N times. -/
def row (f : Fin n → Bool) := univ.image (fun i => label i (f i))

lemma width (f : Fin n → Bool) : #(row f) = n := by
  rw [row, card_image_of_injective _ (fun _ _ eq => (distinct eq).1), card_univ, Fintype.card_fin]

def Safe (n : ℕ) (U B : Finset ℤ) :=
  ∀ i : Fin n, (∃ v, label i v ∈ B) ∨ ∀ v, label i v ∈ U

/-- If red touches a fresh pair, take its other label. Otherwise take
a label from any fresh pair. -/
lemma pair_reply (safe : Safe n U B) (i : Fin n) (fresh : ∀ v, label i v ∈ U)
    (z : ℤ) : ∃ y ∈ U.erase z, Safe n ((U.erase z).erase y) (insert y B) := by
  suffices ∃ (j : Fin n) (w : Bool), label j w ∈ U.erase z ∧
      ∀ (k : Fin n) (v : Bool), label k v = z → (∃ b, label k b ∈ B) ∨ k = j by
    obtain ⟨j, w, legal, hit⟩ := this
    refine ⟨_, legal, fun k => ?_⟩
    by_cases blue : ∃ v, label k v ∈ B
    · obtain ⟨v, hv⟩ := blue
      exact .inl ⟨v, mem_insert_of_mem hv⟩
    by_cases e : k = j
    · subst k
      exact .inl ⟨w, mem_insert_self _ _⟩
    refine .inr fun v => mem_erase.mpr ⟨fun eq => e (distinct eq).1,
      mem_erase.mpr ⟨?_, (safe k).resolve_left blue v⟩⟩
    exact fun eq => e ((hit k v eq).resolve_left blue)
  by_cases threat : ∃ (j : Fin n) (v : Bool), label j v = z ∧ ¬∃ w, label j w ∈ B
  · obtain ⟨j, v, rfl, untouched⟩ := threat
    refine ⟨j, !v, mem_erase.mpr ⟨?_, (safe j).resolve_left untouched _⟩,
      fun k w h => .inr (distinct h).1⟩
    intro e
    have := (distinct e).2
    cases v <;> contradiction
  have pick : ∃ v, label i v ≠ z := by
    by_contra! all
    have := (distinct ((all true).trans (all false).symm)).2
    contradiction
  obtain ⟨w, ne⟩ := pick
  exact ⟨i, w, mem_erase.mpr ⟨ne, fresh _⟩, fun k v h =>
    .inl (by by_contra no; exact threat ⟨k, v, h, no⟩)⟩

lemma pairing (enough : ∀ f : Fin n → Bool, N ≤ #{i | rows i = row f})
    (safe : Safe n U B) : Force rows N U B := by
  induction U using Finset.strongInductionOn generalizing B with
  | _ U ih =>
    by_cases done : ∀ i : Fin n, ∃ v, label i v ∈ B
    · choose f hf using done
      apply Force.won
      refine (enough f).trans (card_le_card fun i hi => mem_filter.mpr ⟨mem_univ _, ?_⟩)
      rw [(mem_filter.mp hi).2]
      exact image_subset_iff.mpr (fun j _ => hf j)
    push Not at done
    obtain ⟨i, hi⟩ := done
    have fresh := (safe i).resolve_left (by simpa using hi)
    choose reply legal next using pair_reply safe i fresh
    refine .play ⟨_, fresh true⟩ reply (fun z _ => legal z) fun z hz => ?_
    exact ih _ (Finset.ssubset_of_subset_of_ssubset (erase_subset _ _) (erase_ssubset hz)) (next z)

lemma build (space : N * 2 ^ n ≤ m) : Possible m n N := by
  classical
  by_cases zero : N = 0
  · subst N
    exact ⟨fun _ => row (fun _ : Fin n => false), fun _ => width _, .won (Nat.zero_le _)⟩
  obtain ⟨e⟩ : Nonempty ((Fin N × (Fin n → Bool)) ↪ Fin m) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_fun] using space)
  let rows := Function.extend e (fun p => row p.2) (fun _ => row (fun _ : Fin n => false))
  have copy (j : Fin N) (f : Fin n → Bool) : rows (e (j, f)) = row f :=
    e.injective.extend_apply _ _ _
  refine ⟨rows, ?_, pairing (n := n) ?_ ?_⟩
  · intro i
    by_cases mem : ∃ p, e p = i
    · obtain ⟨⟨j, f⟩, rfl⟩ := mem
      rw [copy, width]
    · simp [rows, mem, width]
  · intro f
    rw [← Fintype.card_fin N, ← card_univ]
    exact card_le_card_of_injOn (fun j => e (j, f))
      (fun j _ => mem_filter.mpr ⟨mem_univ _, copy j f⟩)
      (fun _ _ _ _ eq => (Prod.mk.inj (e.injective eq)).1)
  · intro i
    right
    intro v
    let j : Fin N := ⟨0, Nat.pos_of_ne_zero zero⟩
    refine mem_biUnion.mpr ⟨e (j, fun _ => v), mem_univ _, ?_⟩
    rw [copy]
    exact mem_image.mpr ⟨i, mem_univ _, rfl⟩

public theorem solution (m n : ℕ) :
    IsGreatest {N | Possible m n N} (m / 2 ^ n) := by
  refine ⟨build (Nat.div_mul_le_self _ _), ?_⟩
  rintro N ⟨rows, len, h⟩
  apply (Nat.le_div_iff_mul_le (Nat.two_pow_pos n)).mpr
  refine (potential len h (by simp)).trans ?_
  have val (i : Fin m) : weight (univ.biUnion rows) ∅ (rows i) = 1 := by
    have sub : rows i ⊆ univ.biUnion rows := subset_biUnion_of_mem rows (mem_univ i)
    simp [weight, sub]
  simp [val]

end Bariz.Turkey.TST2026.P4
