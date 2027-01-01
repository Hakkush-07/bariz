module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fin.Rev
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Turkey Team Selection Test 1989, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h553574p3216006)

## Restatement

There is one stone on each square of an $n\times n$ chessboard.
Two stones are adjacent if their squares share an edge. Rearrange
the stones, again placing one on each square, so that every pair
of adjacent stones remains adjacent. Find all such rearrangements
in which at least one corner stone stays in place.

## Solution

The possibilities are the identity and reflection in either
diagonal. All three work, and they coincide when $n=1$.

Number the rows and columns from $0$ to $m=n-1$. The shortest
path between two squares has length equal to the sum of the
absolute differences of their coordinates. As adjacent squares
remain adjacent, no distance increases. The sum of all distances
stays the same because we merely permute the squares. Hence every
distance is preserved.

Name a fixed corner $O=(0,0)$, and let $A=(m,0)$ and $B=(0,m)$.
These two squares are at distance $2m$ from each other, so their
images must be opposite corners. Both images are at distance $m$
from $O$, hence $A,B$ are fixed or exchanged.

A square $(x,y)$ is determined by its distances $x+y$ and
$m-x+y$ from $O$ and $A$. If $A$ stays fixed, every square does.
If $A$ goes to $B$, these distances force $(x,y)$ to go to
$(y,x)$. This is reflection in the diagonal through $O$. $\square$

## Formalization

We use $m+1$ for the side length, and keep the same coordinate
system for all four choices of the fixed corner.
-/

namespace Bariz.Turkey.TST1989.P4

open Finset

public abbrev Board (m : ℕ) := Fin (m + 1) × Fin (m + 1)

variable {m : ℕ}

private def gap (a b : Fin (m + 1)) := (a.val - b.val) + (b.val - a.val)

private def steps (p q : Board m) := gap p.1 q.1 + gap p.2 q.2

@[expose] public def Adjacent (p q : Board m) : Prop :=
  ((p.1.val + 1 = q.1.val ∨ q.1.val + 1 = p.1.val) ∧ p.2 = q.2) ∨
  ((p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val) ∧ p.1 = q.1)

@[expose] public def Corner (p : Board m) : Prop :=
  (p.1 = 0 ∨ p.1 = Fin.last m) ∧ (p.2 = 0 ∨ p.2 = Fin.last m)

private lemma adjacent_iff (p q : Board m) : Adjacent p q ↔ steps p q = 1 := by
  unfold Adjacent steps gap
  omega

private lemma triangle (p q r : Board m) : steps p r ≤ steps p q + steps q r := by
  have axis (a b c : Fin (m + 1)) : gap a c ≤ gap a b + gap b c := by
    unfold gap
    omega
  unfold steps
  have := axis p.1 q.1 r.1
  have := axis p.2 q.2 r.2
  omega

private lemma toward (a b : Fin (m + 1)) (ne : a ≠ b) :
    ∃ c : Fin (m + 1), gap a c = 1 ∧ 1 + gap c b = gap a b := by
  unfold gap
  rcases ne.lt_or_gt with lt | gt
  · exact ⟨⟨a.val + 1, by omega⟩, by dsimp; omega, by dsimp; omega⟩
  · exact ⟨⟨a.val - 1, by omega⟩, by dsimp; omega, by dsimp; omega⟩

private lemma next (p q : Board m) (ne : p ≠ q) :
    ∃ r, Adjacent p r ∧ 1 + steps r q = steps p q := by
  by_cases h : p.1 = q.1
  · obtain ⟨c, one, less⟩ := toward p.2 q.2 (fun eq => ne (Prod.ext h eq))
    refine ⟨(p.1, c), (adjacent_iff _ _).mpr ?_, ?_⟩
    · simp [steps, one, show gap p.1 p.1 = 0 by simp [gap]]
    · change 1 + (gap p.1 q.1 + gap c q.2) = gap p.1 q.1 + gap p.2 q.2
      omega
  obtain ⟨c, one, less⟩ := toward p.1 q.1 h
  refine ⟨(c, p.2), (adjacent_iff _ _).mpr ?_, ?_⟩
  · simp [steps, one, show gap p.2 p.2 = 0 by simp [gap]]
  · change 1 + (gap c q.1 + gap p.2 q.2) = gap p.1 q.1 + gap p.2 q.2
    omega

private lemma isometry (f : Equiv.Perm (Board m))
    (adj : ∀ p q, Adjacent p q → Adjacent (f p) (f q)) (p q : Board m) :
    steps (f p) (f q) = steps p q := by
  have le (a b : Board m) : steps (f a) (f b) ≤ steps a b := by
    induction a using WellFounded.induction (measure (fun x => steps x b)).wf with
    | h a ih =>
      by_cases eq : a = b
      · simp [eq, steps, gap]
      obtain ⟨r, ar, rb⟩ := next a b eq
      have d := ih r (show steps r b < steps a b by omega)
      have tri := triangle (f a) (f r) (f b)
      rw [(adjacent_iff _ _).mp (adj a r ar)] at tri
      omega
  let e := Equiv.prodCongr f f
  let D := fun z : Board m × Board m => steps z.1 z.2
  have all : ∀ z ∈ univ, D (e z) = D z :=
    (sum_eq_sum_iff_of_le (fun z _ => show D (e z) ≤ D z from le _ _)).mp (e.sum_comp D)
  exact all (p, q) (mem_univ _)

private abbrev O (m : ℕ) : Board m := (0, 0)
private abbrev A (m : ℕ) : Board m := (Fin.last m, 0)
private abbrev B (m : ℕ) : Board m := (0, Fin.last m)
private abbrev D (m : ℕ) : Board m := (Fin.last m, Fin.last m)

private lemma fromO (p : Board m) : steps (O m) p = p.1.val + p.2.val := by
  simp [steps, gap]

private lemma fromA (p : Board m) : steps (A m) p = m - p.1.val + p.2.val := by
  simp only [steps, gap, Fin.val_last, Fin.val_zero]
  omega

private lemma fromB (p : Board m) : steps (B m) p = p.1.val + (m - p.2.val) := by
  simp only [steps, gap, Fin.val_last, Fin.val_zero]
  omega

private lemma fromD (p : Board m) : steps (D m) p = m - p.1.val + (m - p.2.val) := by
  simp only [steps, gap, Fin.val_last]
  omega

private lemma endpoint {p q : Board m} (h : steps p q = 2 * m) : Corner p := by
  have axis (a b : Fin (m + 1)) : gap a b ≤ m := by unfold gap; omega
  have extreme (a b : Fin (m + 1)) (ha : gap a b = m) : a = 0 ∨ a = Fin.last m := by
    unfold gap at ha
    simp only [Fin.ext_iff, Fin.val_zero, Fin.val_last]
    omega
  have := axis p.1 q.1
  have := axis p.2 q.2
  unfold steps at h
  exact ⟨extreme _ q.1 (by omega), extreme _ q.2 (by omega)⟩

private lemma corners (f : Equiv.Perm (Board m))
    (iso : ∀ p q, steps (f p) (f q) = steps p q)
    (fixed : ∃ p, Corner p ∧ f p = p) :
    (f (O m) = O m ∧ (f (A m) = A m ∨ f (A m) = B m)) ∨
    (f (A m) = A m ∧ (f (O m) = O m ∨ f (O m) = D m)) := by
  have od : steps (D m) (O m) = 2 * m := by simp [fromD, O, Nat.two_mul]
  have ba : steps (B m) (A m) = 2 * m := by simp [fromB, A, Nat.two_mul]
  have one : f (O m) = O m ∨ f (A m) = A m := by
    obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, h⟩ := fixed
    change x = 0 ∨ x = Fin.last m at hx
    change y = 0 ∨ y = Fin.last m at hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact .inl h
    · right
      have eq := (iso (B m) (A m)).trans ba
      change f (B m) = B m at h
      rw [h, fromB] at eq
      simp only [A, Prod.ext_iff, Fin.ext_iff, Fin.val_last, Fin.val_zero] at eq ⊢
      omega
    · exact .inr h
    · left
      have eq := (iso (D m) (O m)).trans od
      change f (D m) = D m at h
      rw [h, fromD] at eq
      simp only [O, Prod.ext_iff, Fin.ext_iff, Fin.val_zero] at eq ⊢
      omega
  rcases one with fix | fix
  · left
    refine ⟨fix, ?_⟩
    have co := endpoint ((iso (A m) (B m)).trans (by simp [fromA, B, Nat.two_mul]))
    have eq := iso (O m) (A m)
    rw [fix, fromO, fromO] at eq
    simp only [Corner, A, B, Prod.ext_iff, Fin.ext_iff, Fin.val_zero, Fin.val_last] at co eq ⊢
    omega
  · right
    refine ⟨fix, ?_⟩
    have co := endpoint ((iso (O m) (D m)).trans (by simp [fromO, D, Nat.two_mul]))
    have eq := iso (A m) (O m)
    rw [fix, fromA, fromA] at eq
    simp only [Corner, D, O, Prod.ext_iff, Fin.ext_iff, Fin.val_zero, Fin.val_last] at co eq ⊢
    omega

public theorem solution (m : ℕ) (f : Equiv.Perm (Board m)) :
    ((∀ p q, Adjacent p q → Adjacent (f p) (f q)) ∧ (∃ p, Corner p ∧ f p = p)) ↔
      (∀ p, f p = p) ∨ (∀ p, f p = (p.2, p.1)) ∨
        (∀ p, f p = (p.2.rev, p.1.rev)) := by
  constructor
  · rintro ⟨adj, fixed⟩
    have iso := isometry f adj
    have identity (ho : f (O m) = O m) (ha : f (A m) = A m) (p : Board m) : f p = p := by
      have x := iso (O m) p
      have y := iso (A m) p
      rw [ho, fromO, fromO] at x
      rw [ha, fromA, fromA] at y
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    rcases corners f iso fixed with ⟨ho, ha | hb⟩ | ⟨ha, ho | hd⟩
    · exact .inl (identity ho ha)
    · right; left
      intro p
      have x := iso (O m) p
      have y := iso (A m) p
      rw [ho, fromO, fromO] at x
      rw [hb, fromB, fromA] at y
      exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
    · exact .inl (identity ho ha)
    right; right
    intro p
    have x := iso (O m) p
    have y := iso (A m) p
    rw [hd, fromD, fromO] at x
    rw [ha, fromA, fromA] at y
    simp only [Prod.ext_iff, Fin.ext_iff, Fin.val_rev]
    omega
  rintro (id | diag | other)
  · exact ⟨fun p q h => by rw [id, id]; exact h, O m, ⟨.inl rfl, .inl rfl⟩, id _⟩
  · refine ⟨?_, O m, ⟨.inl rfl, .inl rfl⟩, diag _⟩
    intro p q h
    rw [diag, diag]
    exact Or.symm h
  refine ⟨?_, A m, ⟨.inr rfl, .inl rfl⟩, ?_⟩
  · intro p q h
    rw [other, other]
    simp only [Adjacent, Fin.ext_iff, Fin.val_rev] at h ⊢
    omega
  rw [other, A, Fin.rev_last, Fin.rev_zero]

end Bariz.Turkey.TST1989.P4
