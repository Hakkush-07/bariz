module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Akdeniz University Mathematical Olympiad 1997, High School 2, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1191676p5815294)

## Restatement

A positive real number is written at each vertex of a $1997$-gon.
Each number is either the arithmetic mean or the geometric mean of the
two adjacent numbers. Prove that all the numbers are equal.

## Solution

Take a vertex with the largest number $M$. Both neighbors are at most
$M$, and if either were smaller, both their arithmetic and geometric
means would be less than $M$. Thus the neighbors also have value $M$.
Continuing around the polygon finishes the proof. $\square$
-/

namespace Bariz.Turkey.Akdeniz1997.P2_4

@[expose] public def Rule {n : ℕ} (f : ZMod n → ℝ) : Prop :=
  ∀ i, f i = (f (i - 1) + f (i + 1)) / 2 ∨
    f i = Real.sqrt (f (i - 1) * f (i + 1))

lemma polygon {n : ℕ} [NeZero n] (f : ZMod n → ℝ) (pos : ∀ i, 0 < f i) (h : Rule f) :
    ∀ i j, f i = f j := by
  obtain ⟨a, _, best⟩ := Finset.exists_max_image Finset.univ f ⟨0, Finset.mem_univ _⟩
  have le (i : ZMod n) := best i (Finset.mem_univ i)
  have step (i : ZMod n) (hi : f i = f a) : f (i + 1) = f a := by
    apply le_antisymm (le _)
    by_contra! lt
    rcases h i with ar | gm
    · linarith [le (i - 1)]
    · have sq : f a ^ 2 = f (i - 1) * f (i + 1) := by
        rw [← hi, gm, Real.sq_sqrt (mul_pos (pos _) (pos _)).le]
      nlinarith [mul_le_mul_of_nonneg_right (le (i - 1)) (pos (i + 1)).le,
        mul_lt_mul_of_pos_left lt (pos a)]
  have cycle (k : ℕ) : f (a + k) = f a := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ, ← add_assoc]; exact step _ ih
  have all (i : ZMod n) : f i = f a := by
    simpa only [ZMod.natCast_zmod_val, add_sub_cancel] using cycle (i - a).val
  exact fun i j => (all i).trans (all j).symm

public theorem solution (f : ZMod 1997 → ℝ) (pos : ∀ i, 0 < f i) (h : Rule f) :
    ∀ i j, f i = f j :=
  polygon f pos h

end Bariz.Turkey.Akdeniz1997.P2_4
