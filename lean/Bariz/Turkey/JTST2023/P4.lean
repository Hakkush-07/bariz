module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Turkey JBMO Team Selection Test 2023, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3063108p27627667)

## Restatement

Aslı distributes $1000$ balls among $30$ boxes as she wishes. Then Aslı
and Zehra take turns removing one ball from any nonempty box, with Aslı
going first. Whoever removes the last ball from a box wins that box.
What is the greatest number of boxes Aslı can guarantee to win?

## Solution

**Answer.** $15$.

Aslı puts one ball in each of $29$ boxes and the remaining $971$ in
the last box. She takes a box containing a single ball whenever possible.
Before her $15$th turn at most $28$ such boxes have been taken, so this
guarantees her at least $15$ boxes.

For the upper bound, call a box odd if it contains an odd number of balls.
Zehra always takes from an odd box. She can do this since the total number
of balls before her turn is odd.

Consider a pair of moves, first Aslı's and then Zehra's. If Aslı takes
from an even box, the number of odd boxes goes up by one and then down
by one. If she takes from an odd box, it goes down by two over the pair.
Since she can only win a box by taking from an odd box, and initially
there are at most $30$ odd boxes, she wins at most $15$ boxes.

The same argument gives $b$ boxes for $2b$ boxes and $2r$ balls whenever
$r\ge b\ge1$. $\square$
-/

namespace Bariz.Turkey.JTST2023.P4

open Finset

variable {m r k : ℕ}

/-- The number in a box is its current number of balls, possibly zero. -/
@[expose] public def move (a : Fin m → ℕ) (i : Fin m) : Fin m → ℕ :=
  Function.update a i (a i - 1)

/-- A move from a box of size n wins this many boxes. -/
@[expose] public def point (n : ℕ) : ℕ := if n = 1 then 1 else 0

/-- With r rounds left, can Aslı force at least k more boxes?
She chooses a nonempty box and must succeed after every legal reply. -/
@[expose] public def Wins : ℕ → (Fin m → ℕ) → ℕ → Prop
  | 0, _, k => k = 0
  | r + 1, a, k =>
    ∃ i, 0 < a i ∧ ∀ j, 0 < move a i j →
      Wins r (move (move a i) j) (k - point (a i))

@[expose] public def Guarantee (m r k : ℕ) : Prop :=
  ∃ a : Fin m → ℕ, (∑ i, a i) = 2 * r ∧ Wins r a k

/-- Only the chosen box contributes to the change of any such sum. -/
private lemma change_sum (f : ℕ → ℕ) (a : Fin m → ℕ) (i : Fin m) :
    (∑ j, f (move a i j)) + f (a i) = (∑ j, f (a j)) + f (a i - 1) := by
  have other : (∑ j ∈ univ.erase i, f (move a i j)) = ∑ j ∈ univ.erase i, f (a j) := by
    apply sum_congr rfl
    intro j hj
    rw [move, Function.update_of_ne (mem_erase.mp hj).1]
  rw [← add_sum_erase univ (fun j => f (move a i j)) (mem_univ i),
    ← add_sum_erase univ (fun j => f (a j)) (mem_univ i), other, move,
    Function.update_self]
  omega

private lemma remaining {a : Fin m → ℕ} {i : Fin m} (hi : 0 < a i) :
    (∑ j, move a i j) + 1 = ∑ j, a j := by
  have h := change_sum (fun n => n) a i
  omega

private lemma positive {f : Fin m → ℕ} (h : 0 < ∑ i, f i) : ∃ i, 0 < f i := by
  by_contra! zero
  have := sum_eq_zero (s := univ) (f := f) fun i _ => Nat.eq_zero_of_le_zero (zero i)
  omega

private def odds (a : Fin m → ℕ) := ∑ i, a i % 2

private lemma flip {a : Fin m → ℕ} {i : Fin m} (hi : 0 < a i) :
    odds (move a i) + 2 * (a i % 2) = odds a + 1 := by
  have h := change_sum (· % 2) a i
  unfold odds
  omega

private lemma upper {a : Fin m → ℕ} (even : odds a % 2 = 0) (win : Wins r a k) :
    2 * k ≤ odds a := by
  induction r generalizing a k with
  | zero =>
    rw [Wins] at win
    omega
  | succ r ih =>
    rw [Wins] at win
    obtain ⟨i, hi, reply⟩ := win
    have first := flip hi
    have pos : 0 < odds (move a i) := by omega
    obtain ⟨j, hj⟩ := positive pos
    have legal : 0 < move a i j := by omega
    have second := flip legal
    have := ih (by omega) (reply j legal)
    unfold point at this
    split at this <;> omega

private def singles (a : Fin m → ℕ) := ∑ i, point (a i)

private lemma drop (a : Fin m → ℕ) (i : Fin m) : singles a ≤ singles (move a i) + 1 := by
  have h := change_sum point a i
  have : point (a i) ≤ 1 := by unfold point; split <;> decide
  unfold singles
  omega

private lemma lower {a : Fin m → ℕ} (total : (∑ i, a i) = 2 * r)
    (enough : 2 * k ≤ singles a + 1) : Wins r a k := by
  induction r generalizing a k with
  | zero =>
    have le : singles a ≤ ∑ i, a i := by
      apply sum_le_sum
      intro i _
      unfold point
      split <;> omega
    rw [Wins]
    omega
  | succ r ih =>
    have choose : ∃ i, 0 < a i ∧ (0 < k → point (a i) = 1) := by
      by_cases zero : k = 0
      · obtain ⟨i, hi⟩ := positive (f := a) (by omega)
        exact ⟨i, hi, by omega⟩
      have pos : 0 < singles a := by omega
      obtain ⟨i, hi⟩ := positive pos
      have one : a i = 1 := by by_contra ne; simp [point, ne] at hi
      exact ⟨i, by omega, fun _ => by simp [point, one]⟩
    obtain ⟨i, hi, good⟩ := choose
    rw [Wins]
    refine ⟨i, hi, fun j hj => ?_⟩
    have := remaining hi
    have := remaining hj
    have := drop a i
    have := drop (move a i) j
    apply ih <;> omega

public theorem even_game {b : ℕ} (hb : 0 < b) (hr : b ≤ r) :
    IsGreatest {k | Guarantee (2 * b) r k} b := by
  constructor
  · let last : Fin (2 * b) := ⟨0, by omega⟩
    let a : Fin (2 * b) → ℕ := fun i => 1 + if i = last then 2 * (r - b) else 0
    have total : (∑ i, a i) = 2 * r := by
      simp [a, sum_add_distrib]
      omega
    refine ⟨a, total, lower total ?_⟩
    have eq : (∑ i ∈ univ.erase last, point (a i)) = (univ.erase last).card := by
      calc
        _ = ∑ _i ∈ univ.erase last, 1 := by
          apply sum_congr rfl
          intro i hi
          simp [a, (mem_erase.mp hi).1, point]
        _ = _ := by simp
    unfold singles
    rw [← add_sum_erase univ _ (mem_univ last), eq, card_erase_of_mem (mem_univ _),
      card_univ, Fintype.card_fin]
    omega
  · rintro k ⟨a, total, win⟩
    have even : odds a % 2 = 0 := by
      rw [odds, ← sum_nat_mod, total]
      omega
    have le : odds a ≤ 2 * b := by
      calc
        _ ≤ ∑ _i : Fin (2 * b), 1 := sum_le_sum fun i _ => by omega
        _ = _ := by simp
    have := upper even win
    omega

public theorem solution : IsGreatest {k | Guarantee 30 500 k} 15 :=
  even_game (b := 15) (r := 500) (by decide) (by decide)

end Bariz.Turkey.JTST2023.P4
