module

public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Turkey Mathematical Olympiad 2007, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h377456p2084519)

## Restatement

Some squares of a $2007\times2007$ board are coloured. For each coloured
square $(i,j)$ let $S_{i,j}$ consist of all coloured squares $(x,y)$ with
$x\le i$ and $y\le j$. At the first step we write $|S_{i,j}|$ in every
coloured square $(i,j)$. At each subsequent step we replace its number by
the sum of the numbers in $S_{i,j}$ at the previous step.

Prove that after finitely many steps every coloured square contains an odd
number.

## Solution

Imagine starting with $1$ in every coloured square. The first application
of the summation rule gives the first step of the problem.

Work modulo $2$. We can recover the old board from the new one by visiting
the coloured squares in order of increasing $i+j$. Indeed, when we reach
$(i,j)$, all the other squares of $S_{i,j}$ have already been recovered.
Subtracting their old entries gives the old entry at $(i,j)$.

There are only finitely many boards modulo $2$, so some two steps have
the same board. Undoing the earlier steps shows that we return to the
all-ones board after a positive number of steps. $\square$
-/

namespace Bariz.Turkey.MO2007.P2

open Finset

public abbrev Cell (n : ℕ) := Fin n × Fin n

variable {n : ℕ}

@[expose] public def rectangle (S : Finset (Cell n)) (p : Cell n) :=
  S.filter fun q => q.1 ≤ p.1 ∧ q.2 ≤ p.2

private def step (S : Finset (Cell n)) (f : Cell n → ZMod 2) (p : Cell n) :=
  if p ∈ S then ∑ q ∈ rectangle S p, f q else 0

private lemma cancel (S : Finset (Cell n)) (f g : Cell n → ZMod 2)
    (h : step S f = step S g) (p : Cell n) (hp : p ∈ S) : f p = g p := by
  let r := fun q : Cell n => q.1.val + q.2.val
  induction p using (measure r).wf.induction with
  | h p ih =>
    have eq := congrFun h p
    have mem : p ∈ rectangle S p := mem_filter.mpr ⟨hp, le_rfl, le_rfl⟩
    simp only [step, hp, ite_true] at eq
    rw [← sum_erase_add _ f mem, ← sum_erase_add _ g mem] at eq
    have prev : ∑ q ∈ (rectangle S p).erase p, f q =
        ∑ q ∈ (rectangle S p).erase p, g q := by
      apply sum_congr rfl
      intro q hq
      obtain ⟨ne, hq⟩ := mem_erase.mp hq
      obtain ⟨hs, a, b⟩ := mem_filter.mp hq
      apply ih q _ hs
      change q.1.val + q.2.val < p.1.val + p.2.val
      by_contra bad
      exact ne (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
    rw [prev] at eq
    exact add_left_cancel eq

@[expose] public def board (S : Finset (Cell n)) : ℕ → Cell n → ℕ
  | 0, _ => 1
  | t + 1, p => ∑ q ∈ rectangle S p, board S t q

public theorem eventually_odd (S : Finset (Cell n)) :
    ∃ t : ℕ, 0 < t ∧ ∀ p ∈ S, Odd (board S t p) := by
  let b := fun (t : ℕ) (p : Cell n) => (board S t p : ZMod 2)
  have undo (i j : ℕ) (h : ∀ p ∈ S, b (i + 1) p = b (j + 1) p) :
      ∀ p ∈ S, b i p = b j p := by
    apply cancel
    funext p
    by_cases hp : p ∈ S
    · simpa [b, board, step, hp] using h p hp
    · simp [step, hp]
  have back (i j : ℕ) (lt : i < j) (h : ∀ p ∈ S, b i p = b j p) :
      ∀ p ∈ S, b 0 p = b (j - i) p := by
    induction i generalizing j with
    | zero => simpa using h
    | succ i ih =>
      cases j with
      | zero => omega
      | succ j => simpa using ih j (by omega) (undo i j h)
  obtain ⟨i, j, ne, he⟩ := Finite.exists_ne_map_eq_of_infinite b
  have ex : ∃ t, 0 < t ∧ ∀ p ∈ S, b 0 p = b t p := by
    rcases lt_or_gt_of_ne ne with lt | lt
    · exact ⟨j - i, by omega, back i j lt (fun p _ => congrFun he p)⟩
    · exact ⟨i - j, by omega, back j i lt (fun p _ => congrFun he.symm p)⟩
  obtain ⟨t, ht, all⟩ := ex
  refine ⟨t, ht, fun p hp => ?_⟩
  have heq := (ZMod.natCast_eq_natCast_iff _ _ _).mp (all p hp).symm
  exact Nat.odd_iff.mpr heq

public theorem solution (S : Finset (Cell 2007)) :
    ∃ t : ℕ, 0 < t ∧ ∀ p ∈ S, Odd (board S t p) :=
  eventually_odd S

end Bariz.Turkey.MO2007.P2
