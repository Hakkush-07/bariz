module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Order.Bounds.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2013, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h527848p3000062)

## Restatement

Pebbles are placed on the unit squares of a $2013\times2013$ chessboard,
at most one per square. Every $19\times19$ square formed by unit squares
contains at least $21$ pebbles. Find the least possible total number of
pebbles.

## Solution

**Answer.** $233625$.

We claim that a board of side $19n+18$ needs at least $n(21n+20)$ pebbles.
This is clear for $n=0$. Suppose we extend such a board by adding $19$
rows below it and $19$ columns to its right.

Starting at the left, fit $n+1$ disjoint $19\times19$ squares in the
new rows. Starting at the top, do the same in the new columns. Since
$19(n+1)$ is one more than the old side length, the two strips share
just one unit square. Thus the added region must contain at least
$42(n+1)-1$ pebbles. This proves the claim by induction, as
$$
n(21n+20)+42(n+1)-1=(n+1)(21(n+1)+20).
$$

Number the rows and columns from $1$. Fill every column whose number
is divisible by $19$. On each row whose number is divisible by $19$,
also put pebbles in the columns numbered $17$ or $18$ modulo $19$.
Every $19\times19$ square contains one full column and two extra pebbles.
The total is
$$
n(19n+18)+2n(n+1)=n(21n+20).
$$
Since $2013=19\cdot105+18$, the result follows. $\square$

## Formalization

Rows and columns start at zero. We sum the occupation numbers over
rectangles with the upper bounds excluded.
-/

namespace Bariz.Turkey.TST2013.P2

open Finset

public abbrev Board := ℕ → ℕ → ℕ

@[expose] public def count (f : Board) (a b c d : ℕ) :=
  ∑ i ∈ Ico a c, ∑ j ∈ Ico b d, f i j

@[expose] public def Good (f : Board) (n : ℕ) : Prop :=
  (∀ i < n, ∀ j < n, f i j ≤ 1) ∧
    ∀ i j : ℕ, i + 19 ≤ n → j + 19 ≤ n → 21 ≤ count f i j (i + 19) (j + 19)

@[expose] public def Possible (n k : ℕ) : Prop :=
  ∃ f, Good f n ∧ count f 0 0 n n = k

variable {f : Board} {n a b c d t : ℕ}

private lemma rows (f : Board) (b d : ℕ) (h : a ≤ t) (k : t ≤ c) :
    count f a b t d + count f t b c d = count f a b c d :=
  sum_Ico_consecutive _ h k

private lemma cols (f : Board) (a c : ℕ) (h : b ≤ t) (k : t ≤ d) :
    count f a b c t + count f a t c d = count f a b c d := by
  unfold count
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_Ico_consecutive (f i) h k

private lemma strips (h : Good f n) (x m : ℕ) (hx : x + 19 ≤ n) (hm : 19 * m ≤ n) :
    21 * m ≤ count f 0 x (19 * m) (x + 19) ∧
    21 * m ≤ count f x 0 (x + 19) (19 * m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ] at hm
    obtain ⟨up, right⟩ := ih (by omega)
    rw [Nat.mul_succ, Nat.mul_succ]
    constructor
    · rw [← rows f x (x + 19) (Nat.zero_le (19 * m)) (by omega)]
      exact Nat.add_le_add up (h.2 _ _ hm hx)
    · rw [← cols f x (x + 19) (Nat.zero_le (19 * m)) (by omega)]
      exact Nat.add_le_add right (h.2 _ _ hx hm)

/-- The row and column of the corner block overlap at most once. -/
private lemma corner (x : ℕ) (h : f x x ≤ 1) :
    count f x x (x + 1) (x + 19) + count f x x (x + 19) (x + 1) ≤
      count f x x (x + 19) (x + 19) + 1 := by
  have cut := rows f x (x + 19) (show x ≤ x + 1 by omega) (show x + 1 ≤ x + 19 by omega)
  have line := rows f x (x + 1) (show x ≤ x + 1 by omega) (show x + 1 ≤ x + 19 by omega)
  have rest := cols f (x + 1) (x + 19) (show x ≤ x + 1 by omega) (show x + 1 ≤ x + 19 by omega)
  have point : count f x x (x + 1) (x + 1) = f x x := by
    simp [count, Nat.Ico_succ_singleton]
  omega

private lemma extend (x : ℕ) (h : Good f (x + 19)) :
    count f 0 0 x x + count f 0 x (x + 1) (x + 19) + count f x 0 (x + 19) (x + 1) ≤
      count f 0 0 (x + 19) (x + 19) + 1 := by
  have r := rows f 0 (x + 19) (Nat.zero_le x) (show x ≤ x + 19 by omega)
  have c := cols f 0 x (Nat.zero_le x) (show x ≤ x + 19 by omega)
  have d := cols f x (x + 19) (Nat.zero_le x) (show x ≤ x + 19 by omega)
  have u := rows f x (x + 19) (Nat.zero_le x) (show x ≤ x + 1 by omega)
  have v := cols f x (x + 19) (Nat.zero_le x) (show x ≤ x + 1 by omega)
  have := corner x (h.1 _ (by omega) _ (by omega))
  omega

private lemma lower (m : ℕ) (h : Good f (19 * m + 18)) :
    m * (21 * m + 20) ≤ count f 0 0 (19 * m + 18) (19 * m + 18) := by
  induction m with
  | zero => simp
  | succ m ih =>
    let x := 19 * m + 18
    rw [show 19 * (m + 1) + 18 = x + 19 by unfold x; omega] at h ⊢
    have sub : Good f x :=
      ⟨fun i hi j hj => h.1 i (by omega) j (by omega),
        fun i j hi hj => h.2 i j (by omega) (by omega)⟩
    have old : m * (21 * m + 20) ≤ count f 0 0 x x := ih sub
    have edge := strips h x (m + 1) le_rfl (by unfold x; omega)
    rw [show 19 * (m + 1) = x + 1 by unfold x; omega] at edge
    have := extend x h
    have step : (m + 1) * (21 * (m + 1) + 20) + 1 =
        m * (21 * m + 20) + 2 * (21 * (m + 1)) := by ring
    omega

private def full (i : ℕ) := if i % 19 = 18 then 1 else 0
private def extra (j : ℕ) := if j % 19 = 16 ∨ j % 19 = 17 then 1 else 0
private def pattern (i j : ℕ) := full j + full i * extra j

private lemma rectangle (a b c d : ℕ) :
    count pattern a b c d = (c - a) * (∑ j ∈ Ico b d, full j) +
      (∑ i ∈ Ico a c, full i) * ∑ j ∈ Ico b d, extra j := by
  unfold count pattern
  simp_rw [sum_add_distrib, ← mul_sum]
  rw [sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_id, ← sum_mul]

private lemma block (g : ℕ → ℕ) (h : ∀ i, g (i + 19) = g i) (x : ℕ) :
    ∑ j ∈ Ico x (x + 19), g j = ∑ j ∈ Ico 0 19, g j := by
  induction x with
  | zero => rfl
  | succ x ih =>
    have e := sum_Ico_consecutive g (show x ≤ x + 1 by omega) (show x + 1 ≤ x + 20 by omega)
    rw [Nat.Ico_succ_singleton, sum_singleton, show x + 20 = x + 19 + 1 by omega,
      sum_Ico_succ_top (show x ≤ x + 19 by omega), h, ih] at e
    exact Nat.add_left_cancel (e.trans (Nat.add_comm _ _))

private lemma long (g : ℕ → ℕ) (h : ∀ i, g (i + 19) = g i) (m : ℕ) :
    ∑ j ∈ Ico 0 (19 * m + 18), g j =
      (∑ j ∈ Ico 0 18, g j) + m * ∑ j ∈ Ico 0 19, g j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 19 * (m + 1) + 18 = 19 * m + 18 + 19 by omega,
      ← sum_Ico_consecutive g (Nat.zero_le (19 * m + 18)) (by omega), block g h, ih,
      Nat.succ_mul, Nat.add_assoc]

private lemma full_period (i : ℕ) : full (i + 19) = full i := by
  simp only [full, Nat.add_mod_right]

private lemma extra_period (i : ℕ) : extra (i + 19) = extra i := by
  simp only [extra, Nat.add_mod_right]

private lemma fill (m : ℕ) : Possible (19 * m + 18) (m * (21 * m + 20)) := by
  have col : ∑ i ∈ Ico 0 19, full i = 1 := by decide +kernel
  have two : ∑ i ∈ Ico 0 19, extra i = 2 := by decide +kernel
  refine ⟨pattern, ⟨?_, ?_⟩, ?_⟩
  · intro i _ j _
    unfold pattern full extra
    split_ifs <;> omega
  · intro i j _ _
    rw [rectangle, block full full_period j, block full full_period i,
      block extra extra_period j,
      col, two, Nat.add_sub_cancel_left]
  · have last : ∑ i ∈ Ico 0 18, full i = 0 := by decide +kernel
    have pair : ∑ i ∈ Ico 0 18, extra i = 2 := by decide +kernel
    rw [rectangle, Nat.sub_zero, long full full_period, long extra extra_period,
      last, pair, col, two]
    ring

public theorem minimum (m : ℕ) :
    IsLeast {k | Possible (19 * m + 18) k} (m * (21 * m + 20)) := by
  refine ⟨fill m, ?_⟩
  rintro k ⟨f, h, rfl⟩
  exact lower m h

public theorem solution : IsLeast {k | Possible 2013 k} 233625 := minimum 105

end Bariz.Turkey.TST2013.P2
