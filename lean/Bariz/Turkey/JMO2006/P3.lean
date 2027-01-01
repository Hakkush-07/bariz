module

public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Int.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Turkey Junior Mathematical Olympiad 2006, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h517356p2910514)

## Restatement

Initially every square of a $3\times3$ chessboard contains $0$. In each
move we choose two squares sharing an edge and either add $1$ to both
entries or subtract $1$ from both. Prove that no finite sequence of moves
can make all nine entries equal to $2$.

## Solution

Colour the squares alternately black and white, with black corners. Every
move changes the sum on black squares and the sum on white squares by
the same amount. These sums therefore remain equal, but the proposed
final position would give $10$ and $8$. $\square$
-/

namespace Bariz.Turkey.JMO2006.P3

public abbrev Square := Fin 3 × Fin 3
public abbrev Board := Square → ℤ

@[expose] public def Adjacent (p q : Square) : Prop :=
  (p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val)) ∨
  (p.2 = q.2 ∧ (p.1.val + 1 = q.1.val ∨ q.1.val + 1 = p.1.val))

@[expose] public def addPair (B : Board) (p q : Square) (d : ℤ) : Board :=
  fun i => B i + (if i = p then d else 0) + (if i = q then d else 0)

public inductive Reachable : Board → Prop where
  | initial : Reachable (fun _ => 0)
  | step {B : Board} {p q : Square} {d : ℤ} (prev : Reachable B)
      (edge : Adjacent p q) (sign : d = 1 ∨ d = -1) : Reachable (addPair B p q d)

private def colour (i : Square) : ℤ :=
  if (i.1.val + i.2.val) % 2 = 0 then 1 else -1

private lemma opposite {p q : Square} (h : Adjacent p q) : colour p = -colour q := by
  unfold Adjacent at h
  unfold colour
  simp only [Fin.ext_iff] at h
  split <;> split <;> omega

private lemma invariant {B : Board} (h : Reachable B) : ∑ i, colour i * B i = 0 := by
  induction h with
  | initial => simp
  | step _ edge _ ih =>
    simp only [addPair, mul_add, Finset.sum_add_distrib, ih, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, opposite edge]
    ring

public theorem solution : ¬Reachable (fun _ => 2) := by
  intro h
  have ne : (∑ i, colour i * 2) ≠ 0 := by decide +kernel
  exact ne (invariant h)

end Bariz.Turkey.JMO2006.P3
