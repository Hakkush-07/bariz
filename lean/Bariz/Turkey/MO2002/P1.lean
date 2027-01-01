module

public import Mathlib.Data.Nat.Dist
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith

/-!
# Turkey Mathematical Olympiad 2002, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h396109p2202293)

## Restatement

At the points $1,\ldots,n$ on a line we place $1,\ldots,n$ apples in some
order, where $n\ge2$. Three children each choose one of the points, possibly
the same one. At each point the apples are shared equally among the children
closest to it. A configuration is stable if no child can increase their share
by moving alone. For which $n$ can we choose the order of the apples so that
a stable configuration exists?

## Solution

**Answer.** $2\le n\le6$.

Write the chosen positions as $x\le y\le z$, and let $P,W,Q$ be the numbers
of apples to the left of $y$, at $y$, and to the right of $y$, respectively.
The left child can secure $P$ by going to $y-1$ if it exists. Similarly
the right child can secure $Q$. The middle child thus gets at most $W$.
Moreover $x$ and $z$ are at most one step from $y$. For instance if
$x<y-1$ the left child gets less than $P$.

Suppose first that all positions are distinct. The middle child could move
to $x$ and receive $P/2+W/3$, or to $z$ and receive $Q/2+W/3$. The
apples at $y$ are now shared by all three. Thus $3P,3Q\le4W$, giving
$$
n(n+1)/2=P+W+Q\le11W/3<4n.
$$

If $x=y<z$, the left and middle children get equal shares, each at most $W$.
The right child gets at most the apples at $z$ plus $W$, since the middle
child could move to $z+1$ and take all the apples beyond $z$. This gives
a total strictly less than $4n$, since $y,z$ have different numbers of
apples. The reflected case is similar. If all positions coincide the total
is at most $3W$.

Here are examples. The last three entries in each line give the positions.
Checking each possible move gives stability in every case.

```
2    1 2            1 2 2
3    1 2 3          2 2 3
4    1 2 3 4        2 3 4
5    1 4 5 2 3      2 3 4
6    1 2 4 6 3 5    3 4 5
```

$\square$

## Formalization

Positions and apple counts are indexed from zero. We add one to each entry
of the permutation and measure gains in sixths of an apple.
-/

namespace Bariz.Turkey.MO2002.P1

open Finset

/-- Share of a pile won by the first of the three children. -/
@[expose] public def share (d e f : ℕ) :=
  if e < d ∨ f < d then 0 else if d = e ∧ d = f then 2 else if d = e ∨ d = f then 3 else 6

variable {n : ℕ} (p : Fin n → Fin n)

@[expose] public def gain (x y z : Fin n) :=
  ∑ i, ((p i).val + 1) * share (Nat.dist x i) (Nat.dist y i) (Nat.dist z i)

public def Stable (x y z : Fin n) :=
  (∀ t, gain p t y z ≤ gain p x y z) ∧
  (∀ t, gain p t x z ≤ gain p y x z) ∧
  (∀ t, gain p t x y ≤ gain p z x y)

public def Possible (n : ℕ) :=
  ∃ p : Fin n → Fin n, Function.Injective p ∧
    ∃ x y z, x ≤ y ∧ y ≤ z ∧ Stable p x y z

private def left (y : Fin n) := ∑ i, if i < y then (p i).val + 1 else 0
private def right (y : Fin n) := ∑ i, if y < i then (p i).val + 1 else 0

private lemma piles (y : Fin n) :
    left p y + ((p y).val + 1) + right p y = ∑ i, ((p i).val + 1) := by
  have atY : (p y).val + 1 = ∑ i, if i = y then (p i).val + 1 else 0 := by simp
  rw [atY, left, right, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by split_ifs <;> omega

private lemma total (inj : Function.Injective p) :
    2 * (∑ i, ((p i).val + 1)) = n * (n + 1) := by
  rw [Fintype.sum_bijective p ⟨inj, Finite.surjective_of_injective inj⟩ _
    (fun i => i.val + 1) (fun _ => rfl)]
  suffices ∀ k : ℕ, 2 * (∑ i : Fin k, (i.val + 1)) = k * (k + 1) from this n
  intro k
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    nlinarith

private lemma splitSix (x y z : Fin n) :
    gain p x y z + gain p y x z + gain p z x y = 6 * ∑ i, ((p i).val + 1) := by
  have eq (a b c) : share a b c + share b a c + share c a b = 6 := by
    unfold share; split_ifs <;> omega
  unfold gain
  rw [← sum_add_distrib, ← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← mul_add, ← mul_add, eq, mul_comm]

private lemma order {y z : Fin n} (yz : y ≤ z) (x : Fin n)
    (best : ∀ t, gain p t y z ≤ gain p x y z) :
    6 * left p y ≤ gain p x y z ∧ y.val ≤ x.val + 1 := by
  have secure : 6 * left p y ≤ gain p x y z := by
    by_cases pos : 0 < y.val
    · let t : Fin n := ⟨y.val - 1, by omega⟩
      refine le_trans ?_ (best t)
      rw [left, mul_sum, gain]
      apply sum_le_sum
      intro i _
      by_cases iy : i < y
      · have e : share (Nat.dist t i) (Nat.dist y i) (Nat.dist z i) = 6 := by
          unfold share Nat.dist t
          dsimp; split_ifs <;> omega
        rw [ite_eq_left iy, e, mul_comm]
      · simp [iy]
    · have : ∀ i : Fin n, ¬i < y := by intros; omega
      simp [left, this]
  refine ⟨secure, ?_⟩
  by_contra! gap
  apply secure.not_gt
  rw [gain, left, mul_sum]
  apply sum_lt_sum
  · intro i _
    by_cases iy : i < y
    · rw [ite_eq_left iy, mul_comm 6]
      exact Nat.mul_le_mul_left _ (by unfold share; split_ifs <;> decide)
    · have e : Nat.dist y i < Nat.dist x i := by unfold Nat.dist; omega
      simp [share, e, iy]
  · let i : Fin n := ⟨y.val - 1, by omega⟩
    refine ⟨i, mem_univ _, ?_⟩
    have iy : i < y := by simp only [Fin.lt_def, i]; omega
    have e : share (Nat.dist x i) (Nat.dist y i) (Nat.dist z i) < 6 := by
      unfold share Nat.dist i
      dsimp; split_ifs <;> omega
    rw [ite_eq_left iy, mul_comm 6]
    exact (Nat.mul_lt_mul_of_pos_left e (by omega))

private lemma orderRight {y z : Fin n} (yz : z ≤ y) (x : Fin n)
    (best : ∀ t, gain p t z y ≤ gain p x z y) :
    6 * right p y ≤ gain p x z y ∧ x.val ≤ y.val + 1 := by
  have secure : 6 * right p y ≤ gain p x z y := by
    by_cases pos : y.val + 1 < n
    · let t : Fin n := ⟨y.val + 1, by omega⟩
      refine le_trans ?_ (best t)
      rw [right, mul_sum, gain]
      apply sum_le_sum
      intro i _
      by_cases iy : y < i
      · have e : share (Nat.dist t i) (Nat.dist z i) (Nat.dist y i) = 6 := by
          unfold share Nat.dist t
          dsimp; split_ifs <;> omega
        rw [ite_eq_left iy, e, mul_comm]
      · simp [iy]
    · have : ∀ i : Fin n, ¬y < i := by intros; omega
      simp [right, this]
  refine ⟨secure, ?_⟩
  by_contra! gap
  apply secure.not_gt
  rw [gain, right, mul_sum]
  apply sum_lt_sum
  · intro i _
    by_cases iy : y < i
    · rw [ite_eq_left iy, mul_comm 6]
      exact Nat.mul_le_mul_left _ (by unfold share; split_ifs <;> decide)
    · have e : Nat.dist y i < Nat.dist x i := by unfold Nat.dist; omega
      simp [share, e, iy]
  · let i : Fin n := ⟨y.val + 1, by omega⟩
    refine ⟨i, mem_univ _, ?_⟩
    have iy : y < i := by simp only [Fin.lt_def, i]; omega
    have e : share (Nat.dist x i) (Nat.dist z i) (Nat.dist y i) < 6 := by
      unfold share Nat.dist i
      dsimp; split_ifs <;> omega
    rw [ite_eq_left iy, mul_comm 6]
    exact (Nat.mul_lt_mul_of_pos_left e (by omega))

private lemma upper (possible : Possible n) (hn : 7 ≤ n) : False := by
  obtain ⟨p, inj, x, y, z, xy, yz, l, m, r⟩ := possible
  obtain ⟨lp, dx⟩ := order p yz x l
  obtain ⟨rq, dz⟩ := orderRight p xy z r
  have S := total p inj
  have all := piles p y
  have paid := splitSix p x y z
  have big : 8 * n ≤ n * (n + 1) := by
    rw [mul_comm 8]; exact Nat.mul_le_mul_left n (by omega)
  have small : gain p y x z ≤ 6 * ((p y).val + 1) := by omega
  by_cases a : x = y
  · subst x
    by_cases b : y = z
    · subst z; omega
    have tail : right p y = (p z).val + 1 + right p z := by
      have hz : (p z).val + 1 = ∑ i, if i = z then (p i).val + 1 else 0 := by simp
      rw [hz, right, right, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by split_ifs <;> omega
    have := (orderRight p yz y m).1
    have : p y ≠ p z := fun e => b (inj e)
    omega
  by_cases b : y = z
  · subst z
    have head : left p y = (p x).val + 1 + left p x := by
      have hx : (p x).val + 1 = ∑ i, if i = x then (p i).val + 1 else 0 := by simp
      rw [hx, left, left, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by split_ifs <;> omega
    have := (order p xy y m).1
    have : p x ≠ p y := fun e => a (inj e)
    omega
  have side (i : Fin n) (iy : i < y) :
      share (Nat.dist x i) (Nat.dist x i) (Nat.dist z i) = 3 := by
    unfold share Nat.dist; split_ifs <;> omega
  have side' (i : Fin n) (iy : y < i) :
      share (Nat.dist z i) (Nat.dist x i) (Nat.dist z i) = 3 := by
    unfold share Nat.dist; split_ifs <;> omega
  have atY : (p y).val + 1 = ∑ i, if i = y then (p i).val + 1 else 0 := by simp
  have first : 3 * left p y + 2 * ((p y).val + 1) ≤ gain p x x z := by
    rw [atY, left, gain, mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    rcases lt_trichotomy i y with lt | rfl | gt
    · simp only [ite_eq_left lt, ite_eq_right lt.ne, side i lt]
      omega
    · have q : share (Nat.dist x i) (Nat.dist x i) (Nat.dist z i) = 2 := by
        unfold share Nat.dist; split_ifs <;> omega
      simp [q]; omega
    · simp [gt.ne', gt.not_gt]
  have last : 3 * right p y + 2 * ((p y).val + 1) ≤ gain p z x z := by
    rw [atY, right, gain, mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    rcases lt_trichotomy i y with lt | rfl | gt
    · simp [lt.ne, lt.not_gt]
    · have q : share (Nat.dist z i) (Nat.dist x i) (Nat.dist z i) = 2 := by
        unfold share Nat.dist; split_ifs <;> omega
      simp [q]; omega
    · simp only [ite_eq_left gt, ite_eq_right gt.ne', side' i gt]
      omega
  have := m x
  have := m z
  omega

public theorem solution (n : ℕ) (hn : 2 ≤ n) : Possible n ↔ n ≤ 6 := by
  constructor
  · exact fun h => le_of_not_gt fun g => upper h g
  intro h
  have cases : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl
  · refine ⟨![0, 1], ?_, 0, 1, 1, by decide, by decide, ?_⟩
    · unfold Function.Injective; decide
    · unfold Stable; decide
  · refine ⟨![0, 1, 2], ?_, 1, 1, 2, by decide, by decide, ?_⟩
    · unfold Function.Injective; decide
    · unfold Stable; decide
  · refine ⟨![0, 1, 2, 3], ?_, 1, 2, 3, by decide, by decide, ?_⟩
    · unfold Function.Injective; decide
    · unfold Stable; decide
  · refine ⟨![0, 3, 4, 1, 2], ?_, 1, 2, 3, by decide, by decide, ?_⟩
    · unfold Function.Injective; decide
    · unfold Stable; decide
  · refine ⟨![0, 1, 3, 5, 2, 4], ?_, 2, 3, 4, by decide, by decide, ?_⟩
    · unfold Function.Injective; decide
    · unfold Stable; decide

end Bariz.Turkey.MO2002.P1
