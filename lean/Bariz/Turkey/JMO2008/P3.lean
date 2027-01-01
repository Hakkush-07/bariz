module

public import Mathlib.Data.Finset.Card

/-!
# Turkey Junior Mathematical Olympiad 2008, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h517362p2910524)

## Restatement

Of $24$ cups on a table, exactly three are upside down. In each move we
turn over four cups. Can we get all the cups right side up in at most
$100$ moves?

## Solution

No. If $r$ of the four cups were upside down, the number of upside-down
cups changes by $4-2r$. Thus it remains odd however many moves we make,
and can never be zero. $\square$
-/

namespace Bariz.Turkey.JMO2008.P3

open Finset

/-- S records the upside-down cups. The two differences together flip T. -/
public inductive Play {n : ℕ} (start : Finset (Fin n)) : ℕ → Finset (Fin n) → Prop where
  | initial : Play start 0 start
  | turn {k S} (prev : Play start k S) (T : Finset (Fin n)) (four : T.card = 4) :
      Play start (k + 1) ((S \ T) ∪ (T \ S))

public theorem parity {n k : ℕ} {A B : Finset (Fin n)} (p : Play A k B) :
    B.card % 2 = A.card % 2 := by
  induction p with
  | initial => rfl
  | @turn k S _ T four ih =>
    have dis : Disjoint (S \ T) (T \ S) := disjoint_left.mpr fun _ a b =>
      (mem_sdiff.mp a).2 (mem_sdiff.mp b).1
    rw [card_union_of_disjoint dis]
    have a := card_sdiff_add_card_inter S T
    have b := card_sdiff_add_card_inter T S
    rw [inter_comm] at b
    omega

public theorem solution {S : Finset (Fin 24)} (h : S.card = 3) :
    ¬∃ k ≤ 100, Play S k ∅ := by
  rintro ⟨_, _, p⟩
  have := parity p
  rw [card_empty, h] at this
  omega

end Bariz.Turkey.JMO2008.P3
