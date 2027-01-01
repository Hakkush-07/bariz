module

public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Turkey Team Selection Test 1994, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h396465p2204694)

## Restatement

Every side and diagonal of a $25$-gon is colored red or white.
Prove that at least $500$ triangles with vertices among the given
vertices have all three sides of the same color.

## Solution

At a vertex incident with $r$ red segments there are
$r(24-r)=144-(r-12)^2\le144$ ways to choose a red segment and a
white one. Each triangle using both colors is counted at exactly
two vertices, namely the endpoints of the side whose color occurs
only once. Hence there are at least
$$
\binom{25}{3}-\frac{25\cdot144}{2}=500
$$
monochromatic triangles. $\square$
-/

namespace Bariz.Turkey.TST1994.P3

open Finset

variable {V : Type} [Fintype V]

private def triples (f : V → V → V → ℕ) := ∑ i, ∑ j, ∑ k, f i j k

private lemma cycle (f : V → V → V → ℕ) :
    triples (fun i j k => f j k i) = triples f := by
  unfold triples
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

private lemma flip (f : V → V → V → ℕ) :
    triples (fun i j k => f i k j) = triples f :=
  sum_congr rfl fun _ _ => sum_comm

variable [LinearOrder V]

private def distinct (i j k : V) : ℕ :=
  if j ≠ i ∧ k ≠ i ∧ k ≠ j then 1 else 0

private lemma allTriples (size : Fintype.card V = 25) :
    triples (distinct (V := V)) = 13800 := by
  have row (i : V) : ∑ j, ∑ k, distinct i j k = 552 := by
    calc
      _ = ∑ j ∈ univ.erase i, ∑ _k ∈ (univ.erase i).erase j, (1 : ℕ) := by
        simp only [← filter_ne', sum_filter, distinct]
        apply sum_congr rfl
        intro j _
        by_cases h : j = i
        · simp [h]
        simp only [ne_eq, ite_not, h, ite_false]
        exact sum_congr rfl fun _ _ => by split_ifs <;> grind
      _ = ∑ _j ∈ univ.erase i, 23 := by
        apply sum_congr rfl
        intro j hj
        simp [card_erase_of_mem hj, size]
      _ = 552 := by simp [size]
  simp [triples, row, size]

variable (c : V → V → Bool)

private def mixed (i j k : V) : ℕ :=
  if j ≠ i ∧ k ≠ i ∧ c i j ≠ c i k then 1 else 0

private lemma vertex (size : Fintype.card V = 25) (i : V) :
    ∑ j, ∑ k, mixed c i j k ≤ 288 := by
  let s := univ.erase i
  let red := s.filter (fun j => c i j = true)
  let white := s.filter (fun j => ¬ c i j = true)
  have total : #red + #white = 24 := by
    unfold red white
    rw [card_filter_add_card_filter_not]
    simp [s, size]
  calc
    _ = (∑ _j ∈ red, ∑ _k ∈ white, 1) + ∑ _j ∈ white, ∑ _k ∈ red, 1 := by
      simp only [red, white, s, ← filter_ne', sum_filter, ← sum_add_distrib, mixed]
      apply sum_congr rfl
      intro j _
      by_cases hj : j = i
      · simp [hj]
      simp only [hj, ne_eq, not_false_eq_true, true_and, ite_true]
      cases c i j <;>
        simp only [Bool.false_eq_true, ite_false, ite_true, not_false_eq_true, not_true_eq_false,
          zero_add, add_zero] <;>
        apply sum_congr rfl <;> intro k _ <;> cases c i k <;> simp [eq_comm]
    _ = #red * #white + #white * #red := by simp
    _ ≤ 288 := by
      have bound : (#red : ℤ) * #white + #white * #red ≤ 288 := by
        rw [show (#white : ℤ) = 24 - #red by omega]
        nlinarith [sq_nonneg ((#red : ℤ) - 12)]
      exact_mod_cast bound

private def mono (i j k : V) : ℕ :=
  if c i j = c j k ∧ c j k = c k i then distinct i j k else 0

/-- Count each monochromatic triangle in increasing vertex order. -/
public def triangle (i j k : V) : ℕ :=
  if i < j ∧ j < k ∧ c i j = c j k ∧ c j k = c k i then 1 else 0

omit [Fintype V] in
private lemma twoCorners (sym : ∀ i j, c i j = c j i) (i j k : V) :
    2 * distinct i j k = 2 * mono c i j k +
      mixed c i j k + mixed c j k i + mixed c k i j := by
  unfold mono distinct mixed
  rw [sym i k, sym j i, sym k j]
  by_cases h : i = j
  · subst j
    simp [sym i k]
  by_cases g : i = k
  · subst k
    simp [sym i j]
  by_cases f : j = k
  · subst k
    simp [sym i j]
  simp only [ne_eq, h, g, f, Ne.symm h, Ne.symm g, Ne.symm f, not_false_eq_true,
    and_self, ite_true, true_and]
  cases c i j <;> cases c j k <;> cases c k i <;> decide

omit [Fintype V] in
private lemma orders (sym : ∀ i j, c i j = c j i) (i j k : V) :
    mono c i j k = triangle c i j k + triangle c j k i + triangle c k i j +
      triangle c i k j + triangle c k j i + triangle c j i k := by
  unfold mono distinct triangle
  rw [sym i k, sym j i, sym k j]
  grind (splits := 16)

private lemma count (size : Fintype.card V = 25) (sym : ∀ i j, c i j = c j i) :
    500 ≤ triples (triangle c) := by
  have rotations (f : V → V → V → ℕ) :
      triples (fun i j k => f k i j) = triples f :=
    (cycle fun i j k => f j k i).trans (cycle f)
  have bound : triples (mixed c) ≤ 25 * 288 := by
    calc
      _ ≤ ∑ _i : V, 288 := sum_le_sum fun i _ => vertex c size i
      _ = _ := by simp [size]
  have first : 2 * triples (distinct (V := V)) =
      2 * triples (mono c) + triples (mixed c) +
        triples (fun i j k => mixed c j k i) + triples (fun i j k => mixed c k i j) := by
    simp only [triples, mul_sum, twoCorners c sym, sum_add_distrib]
  have second : triples (mono c) =
      triples (triangle c) + triples (fun i j k => triangle c j k i) +
      triples (fun i j k => triangle c k i j) + triples (fun i j k => triangle c i k j) +
      triples (fun i j k => triangle c k j i) + triples (fun i j k => triangle c j i k) := by
    simp only [triples, orders c sym, sum_add_distrib]
  rw [cycle (mixed c), rotations (mixed c), allTriples size] at first
  rw [cycle (triangle c), rotations (triangle c), rotations (fun i j k => triangle c i k j),
    cycle (fun i j k => triangle c i k j), flip (triangle c)] at second
  omega

public theorem solution (color : Fin 25 → Fin 25 → Bool)
    (sym : ∀ i j, color i j = color j i) :
    500 ≤ ∑ i, ∑ j, ∑ k, triangle color i j k :=
  count color (Fintype.card_fin _) sym

end Bariz.Turkey.TST1994.P3
