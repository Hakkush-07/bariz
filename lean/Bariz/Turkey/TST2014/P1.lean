module

public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Perm

/-!
# Turkey Team Selection Test 2014, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h580321p3426172)

## Restatement

How many permutations $(a_1,\ldots,a_{2014})$ of $1,\ldots,2014$ satisfy
$i+a_i\le j+a_j$ whenever $1\le i<j\le2014$?

## Solution

**Answer.** $2^{2013}$.

An equivalent condition is that each entry is at most one larger than
the next. Indeed, adding these inequalities gives the condition for any
two positions.

Consider a valid permutation of $1,\ldots,n+1$. The entry $1$ is either
first or immediately preceded by $2$. Deleting it leaves a valid permutation
of $2,\ldots,n+1$, since in the second case the new entry following $2$,
if any, is larger than $2$. Conversely, we may insert $1$ at the start or
immediately after $2$, and both choices work.

Subtracting $1$ from all remaining entries preserves the condition. Thus
the count doubles at every step, starting with one permutation for $n=1$.
For $n=2014$ this gives $2^{2013}$. $\square$

## Formalization

Positions and values both start at zero. A permutation is extended by
increasing all its entries by one and inserting zero.
-/

namespace Bariz.Turkey.TST2014.P1

open Equiv

local macro "positions" : tactic =>
  `(tactic| (simp only [Fin.ext_iff, Fin.val_zero, Fin.val_succ, Fin.lt_def, Fin.le_def] at *
             omega))

@[expose] public def Good {n : ℕ} (p : Perm (Fin n)) : Prop :=
  ∀ i j : Fin n, i < j → i.val + (p i).val ≤ j.val + (p j).val

variable {n : ℕ}

private noncomputable def grow (i : Fin (n + 2)) (p : Perm (Fin (n + 1))) : Perm (Fin (n + 2)) :=
  (Perm.decomposeFin'Symm i p.symm).symm

private lemma new_entry (i : Fin (n + 2)) (p : Perm (Fin (n + 1))) : grow i p i = 0 :=
  Perm.decomposeFin'Symm_symm_eq_zero i p.symm

private lemma old_entry (i : Fin (n + 2)) (p : Perm (Fin (n + 1))) (j : Fin (n + 1)) :
    grow i p (i.succAbove j) = (p j).succ := by
  simpa only [grow, Equiv.symm_apply_apply] using
    Perm.decomposeFin'Symm_symm_succAbove i p.symm (p j)

private lemma shift (i : Fin (n + 2)) (j : Fin (n + 1)) :
    (j.val < i.val ∧ (i.succAbove j).val = j.val) ∨
    (i.val ≤ j.val ∧ (i.succAbove j).val = j.val + 1) := by
  rcases lt_or_ge j.castSucc i with h | h
  · exact .inl ⟨h, by rw [Fin.succAbove_of_castSucc_lt _ _ h]; rfl⟩
  · exact .inr ⟨h, by rw [Fin.succAbove_of_le_castSucc _ _ h]; rfl⟩

private lemma delete {i : Fin (n + 2)} {p : Perm (Fin (n + 1))} (h : Good (grow i p)) :
    Good p ∧ (i = 0 ∨ i = (p.symm 0).succ) := by
  constructor
  · intro x y xy
    have sx := shift i x
    have sy := shift i y
    have e := h (i.succAbove x) (i.succAbove y) (by positions)
    rw [old_entry, old_entry] at e
    by_cases gap : x.val < i.val ∧ i.val ≤ y.val
    · have s := h (i.succAbove x) i (by positions)
      rw [old_entry, new_entry] at s
      positions
    · positions
  · cases i using Fin.cases with
    | zero => exact .inl rfl
    | succ j =>
      have s := h (j.succ.succAbove j) j.succ (by have := shift j.succ j; positions)
      rw [old_entry, new_entry] at s
      have z : p j = 0 := by have := shift j.succ j; positions
      rw [← z, Equiv.symm_apply_apply]
      exact .inr rfl

private lemma insert_zero {i : Fin (n + 2)} {p : Perm (Fin (n + 1))} (h : Good p)
    (hi : i = 0 ∨ i = (p.symm 0).succ) : Good (grow i p) := by
  intro u v
  cases u using Fin.succAboveCases i with
  | x =>
    intro uv
    rw [new_entry]
    positions
  | p x =>
    rw [old_entry]
    have sx := shift i x
    cases v using Fin.succAboveCases i with
    | x =>
      intro lt
      rw [new_entry]
      rcases lt_or_eq_of_le (show x ≤ p.symm 0 by positions) with ht | ht
      · have e := h x (p.symm 0) ht
        rw [Equiv.apply_symm_apply] at e
        positions
      · have z : p x = 0 := by rw [ht, Equiv.apply_symm_apply]
        positions
    | p y =>
      intro lt
      rw [old_entry]
      have sy := shift i y
      have := h x y (by positions)
      positions

private abbrev Words (k : ℕ) := {p : Perm (Fin k) // Good p}

private def place (b : Bool) (p : Perm (Fin (n + 1))) : Fin (n + 2) :=
  if b then (p.symm 0).succ else 0

private noncomputable def extend (z : Bool × Words (n + 1)) : Words (n + 2) :=
  ⟨grow (place z.1 z.2.val) z.2.val, insert_zero z.2.property (by unfold place; split <;> simp)⟩

private lemma extend_bijective : Function.Bijective (extend (n := n)) := by
  constructor
  · rintro ⟨a, ⟨p, hp⟩⟩ ⟨b, ⟨q, hq⟩⟩ e
    have eq : grow (place a p) p = grow (place b q) q := congrArg Subtype.val e
    have same : (place a p, p.symm) = (place b q, q.symm) :=
      Perm.decomposeFin'.symm.injective (Equiv.symm_bijective.injective eq)
    obtain ⟨l, r⟩ := Prod.mk.inj same
    have := Equiv.symm_bijective.injective r
    subst q
    cases a <;> cases b <;> simp_all [place, eq_comm (a := (0 : Fin (n + 2)))]
  · rintro ⟨q, hq⟩
    obtain ⟨⟨i, p⟩, e⟩ := (Perm.decomposeFin'Symm_uncurry_bijective n).surjective q.symm
    have eq : grow i p.symm = q := by
      change Perm.decomposeFin'Symm i p = q.symm at e
      unfold grow
      rw [symm_symm, e, symm_symm]
    rw [← eq] at hq
    obtain ⟨hp, h | h⟩ := delete hq
    · exact ⟨⟨false, ⟨p.symm, hp⟩⟩, Subtype.ext (h ▸ eq : grow 0 p.symm = q)⟩
    · exact ⟨⟨true, ⟨p.symm, hp⟩⟩, Subtype.ext (by
        rw [h] at eq
        exact eq)⟩

public theorem count (k : ℕ) :
    Nat.card {p : Perm (Fin (k + 1)) // Good p} = 2 ^ k := by
  induction k with
  | zero =>
    rw [pow_zero]
    have : Nonempty (Words 1) := ⟨⟨Equiv.refl _, by intro i j h; exact (not_lt_of_ge
      (le_of_eq (Subsingleton.elim _ _)) h).elim⟩⟩
    exact Nat.card_eq_one_iff_unique.mpr
      ⟨⟨fun a b => Subtype.ext (Equiv.ext fun _ => by omega)⟩, this⟩
  | succ k ih =>
    rw [← Nat.card_congr (Equiv.ofBijective extend (extend_bijective (n := k))),
      Nat.card_prod, show Nat.card Bool = 2 by simp [Nat.card_eq_fintype_card], pow_succ']
    rw [ih]

public theorem solution :
    Nat.card {p : Perm (Fin 2014) // Good p} = 2 ^ 2013 := count 2013

end Bariz.Turkey.TST2014.P1
