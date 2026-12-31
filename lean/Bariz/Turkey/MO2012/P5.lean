module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Order.Bounds.Defs
import Mathlib.Combinatorics.SetFamily.FourFunctions
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Positivity

/-!
# Turkey Mathematical Olympiad 2012, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h509406p2862952)

## Restatement

Let $P=\{1,\ldots,20\}^{2012}$, with $x\le y$ if $x_i\le y_i$ for every $i$.
A subset $A$ of $P$ is decreasing if $x\in A$ and $y\le x$ imply $y\in A$.
Similarly, $B$ is increasing if $x\in B$ and $x\le y$ imply $y\in B$.

Find the maximum value of
$$
\frac{|A\cap B|}{|A|\cdot|B|}
$$
over all nonempty decreasing sets $A$ and nonempty increasing sets $B$.

## Solution

**Answer.** $1/20^{2012}$.

We prove that $20^d|A\cap B|\le |A|\cdot|B|$ for any number $d$ of
coordinates. For $d=0$ the space consists of the empty tuple, so this is clear.

For the induction step, group the tuples by their last coordinate $i$. Write
$a_i,b_i$ for the numbers of tuples in the corresponding parts of $A,B$.
The first sequence is nonincreasing and the second is nondecreasing.
Fixing $i$ leaves a decreasing and an increasing set in $d-1$ coordinates.
By induction,
$$
20^d|A\cap B|\le20\sum_i a_i b_i\le\sum_i a_i\sum_j b_j=|A|\cdot|B|.
$$
The second inequality follows by summing $(a_i-a_j)(b_i-b_j)\le0$ over all
pairs. Taking $A=B=P$ gives equality. $\square$

## Formalization

We number each coordinate from zero and use Daykin's inequality in a finite
distributive lattice. Pair each tuple in $A\cap B$ with every tuple in $P$.
All coordinatewise minima lie in $A$, and all coordinatewise maxima in $B$.
-/

namespace Bariz.Turkey.MO2012.P5

open Finset FinsetFamily

/-- Counts for oppositely closed families on a product of chains. -/
public theorem bound {d m : ℕ} {A B : Finset (Fin d → Fin m)}
    (down : ∀ x ∈ A, ∀ y, y ≤ x → y ∈ A)
    (up : ∀ x ∈ B, ∀ y, x ≤ y → y ∈ B) :
    (A ∩ B).card * m ^ d ≤ A.card * B.card := by
  have lo : (A ∩ B) ⊼ univ ⊆ A :=
    infs_subset_iff.mpr fun x hx _ _ => down x (mem_inter.mp hx).1 _ inf_le_left
  have hi : (A ∩ B) ⊻ univ ⊆ B :=
    sups_subset_iff.mpr fun x hx _ _ => up x (mem_inter.mp hx).2 _ le_sup_left
  have h := (le_card_infs_mul_card_sups (A ∩ B) univ).trans
    (Nat.mul_le_mul (card_le_card lo) (card_le_card hi))
  simpa only [card_univ, Fintype.card_fun, Fintype.card_fin] using h

@[expose] public def Values (d m : ℕ) : Set ℝ :=
  {r | ∃ A B : Finset (Fin d → Fin m), A.Nonempty ∧ B.Nonempty ∧
    (∀ x ∈ A, ∀ y, y ≤ x → y ∈ A) ∧ (∀ x ∈ B, ∀ y, x ≤ y → y ∈ B) ∧
    r = ((A ∩ B).card : ℝ) / (A.card * (B.card : ℝ))}

public theorem maximum (d m : ℕ) (hm : 0 < m) :
    IsGreatest (Values d m) (1 / (m : ℝ) ^ d) := by
  have : NeZero m := ⟨hm.ne'⟩
  constructor
  · refine ⟨univ, univ, univ_nonempty, univ_nonempty, fun _ _ _ _ => mem_univ _,
      fun _ _ _ _ => mem_univ _, ?_⟩
    rw [inter_self, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      Nat.cast_pow, div_eq_div_iff (by positivity) (by positivity), one_mul]
  · rintro _ ⟨A, B, ha, hb, down, up, rfl⟩
    have := card_pos.mpr ha
    have := card_pos.mpr hb
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast bound down up

public theorem solution : IsGreatest (Values 2012 20) (1 / (20 : ℝ) ^ 2012) := by
  simpa only [Nat.cast_ofNat] using maximum 2012 20 (by decide)

end Bariz.Turkey.MO2012.P5
