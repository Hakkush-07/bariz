module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Order.Bounds.Defs

import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push

/-!
# Turkey Olympic Revenge 2024, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3373556p31408126)

## Restatement

Let $n$ be a positive integer. Azer starts at $0$ on the number line with
a full tank of capacity $2^n$ and drives to the right, using one unit of
fuel per unit of distance. There is a gas station at every positive integer.
Azer may pass a station or stop there to refill his tank. If he stops at
a station with $k$ thieves, the tank's capacity is divided by $2^k$ before
he fills it.

What is the minimum number of thieves that can be placed at the stations
to make Azer run out of fuel regardless of where he stops?

Proposed by Mehmet Can Baştemir and Deniz Can Karaçelebi

## Solution

**Answer.** $2^{n+1}-1$.

Write $d=2^n$. Put one thief at each of the first $2d-1$ stations. Before
he can reach the next station, the successive distances he can travel are
at most $d,d/2,\ldots,1$. Their sum is $2d-1$ and the next capacity is
less than one.

Conversely, suppose there are fewer than $2d-1$ thieves. Fix a station
beyond all of them. We induct on $n$ and, for fixed $n$, on the distance
to this station. If a safe station is within reach, we move there and
apply induction with the same capacity. This also settles $d=1$.

Otherwise the first $d$ stations are all occupied. Remove one thief at each
of them. There are now fewer than $d-1$ thieves, so by induction a car
starting with capacity $d/2$ can get through.

On this route take the last stop among the first $d$ stations. Such a stop
exists since the smaller car must stop within $d/2$. In the original
problem drive straight to it. If it has $k$ thieves, the capacity upon
leaving is $d/2^k$. The smaller car had capacity at most $d/2$ on arrival
and met $k-1$ thieves there, so it left with at most $d/2^k$. All later
stops have their original numbers of thieves. Thus Azer can follow the
rest of this route. $\square$
-/

namespace Bariz.Turkey.Revenge2024.P6

open Finset

/-- The target L is a safe station beyond every thief. Only the whole part
of the capacity matters since stops are at integers. Taking the whole part
commutes with division by a positive integer and rounding down again. -/
public inductive Route (t : ℕ → ℕ) (L : ℕ) : ℕ → ℕ → Prop where
  | finish {d} (hd : 0 < d) : Route t L L d
  | stop {x y d} (forward : x < y) (fuel : y ≤ x + d)
      (rest : Route t L y (d / 2 ^ t y)) : Route t L x d

@[expose] public def Blocks (n k : ℕ) : Prop :=
  ∃ (t : ℕ → ℕ) (L : ℕ), (∀ i ≥ L, t i = 0) ∧ (∑ i ∈ Ioc 0 L, t i) = k ∧
    ¬ Route t L 0 (2 ^ n)

variable {t u : ℕ → ℕ} {L x d : ℕ}

lemma Route.more (h : Route t L x d) {e : ℕ} (le : d ≤ e) : Route t L x e := by
  induction h generalizing e with
  | finish hr => exact .finish (hr.trans_le le)
  | stop f fuel _ ih =>
    exact .stop f (by omega) (ih (Nat.div_le_div_right le))

lemma barrier (h : Route t L x d) (busy : ∀ i < L, t i = 1) : L < x + 2 * d := by
  induction h with
  | finish => omega
  | @stop x y d f fuel _ ih =>
    by_contra! le
    rw [busy y (by omega), pow_one] at ih
    omega

/-- On the smaller car's route, either we can jump from x straight to
a stop within the first d stations, or no such stop remains to be made. -/
lemma restore
    (busy : ∀ i, x < i → i ≤ x + d → t i = u i + 1)
    (same : ∀ i, x + d < i → t i = u i)
    {y c : ℕ} (route : Route u L y c) (ahead : x ≤ y) (small : c ≤ d / 2) :
    Route t L x d ∨ Route t L y c := by
  induction route with
  | finish pos => exact .inr (.finish pos)
  | @stop y z c f fuel _ ih =>
    rcases ih (by omega) ((Nat.div_le_self _ _).trans small) with ok | rest
    · exact .inl ok
    by_cases near : z ≤ x + d
    · left
      apply Route.stop (show x < z by omega) near
      rw [busy z (by omega) near, pow_succ', ← Nat.div_div_eq_div_mul]
      exact rest.more (Nat.div_le_div_right small)
    · right
      apply Route.stop f fuel
      rwa [same z (by omega)]

def thin (x d : ℕ) (t : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i ≤ x + d then t i - 1 else t i

lemma remove_cost (far : x + d ≤ L) (busy : ∀ i, x < i → i ≤ x + d → 0 < t i) :
    (∑ i ∈ Ioc x L, thin x d t i) + d = ∑ i ∈ Ioc x L, t i := by
  have early : (∑ i ∈ Ioc x (x + d), thin x d t i) + d = ∑ i ∈ Ioc x (x + d), t i := by
    have count : (∑ _i ∈ Ioc x (x + d), (1 : ℕ)) = d := by simp
    conv_lhs => rhs; rw [← count]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    obtain ⟨lo, hi⟩ := mem_Ioc.mp hi
    simp only [thin, hi, ↓reduceIte]
    exact Nat.sub_add_cancel (busy i lo hi)
  have late : (∑ i ∈ Ioc (x + d) L, thin x d t i) = ∑ i ∈ Ioc (x + d) L, t i := by
    apply sum_congr rfl
    intro i hi
    simp [thin, (mem_Ioc.mp hi).1.not_ge]
  rw [← sum_Ioc_consecutive _ (Nat.le_add_right x d) far,
    ← sum_Ioc_consecutive t (Nat.le_add_right x d) far, late, ← early]
  omega

lemma escape (n : ℕ) (t : ℕ → ℕ) (safe : t L = 0) (x : ℕ) (hx : x ≤ L)
    (few : (∑ i ∈ Ioc x L, t i) + 1 < 2 * 2 ^ n) : Route t L x (2 ^ n) := by
  induction n using Nat.strong_induction_on generalizing x t with
  | ind n prev =>
    induction len : L - x using Nat.strong_induction_on generalizing x with
    | ind m ih =>
      by_cases endpt : x = L
      · subst x; exact .finish (by positivity)
      by_cases close : L ≤ x + 2 ^ n
      · apply Route.stop (show x < L by omega) close
        rw [safe, pow_zero, Nat.div_one]
        exact .finish (by positivity)
      by_cases openRoad : ∃ i, x < i ∧ i ≤ x + 2 ^ n ∧ t i = 0
      · obtain ⟨i, gt, hi, free⟩ := openRoad
        apply Route.stop gt hi
        rw [free, pow_zero, Nat.div_one]
        rw [← sum_Ioc_consecutive t gt.le (show i ≤ L by omega)] at few
        exact ih (L - i) (by omega) i (by omega) (by omega) rfl
      push Not at openRoad
      have cost := remove_cost (t := t) (le_of_not_ge close) (fun i a b =>
        Nat.pos_of_ne_zero (openRoad i a b))
      cases n with
      | zero => rw [pow_zero] at few cost; omega
      | succ n =>
        have route := prev n (by omega) (thin x (2 ^ (n + 1)) t)
          (by simp [thin, close, safe]) x hx (by
          rw [pow_succ] at few
          rw [pow_succ] at cost ⊢
          omega)
        rcases restore (d := 2 ^ (n + 1)) (x := x) (t := t) (fun i a b => by
          simp [thin, b, Nat.sub_add_cancel (Nat.pos_of_ne_zero (openRoad i a b))])
          (fun i h => by simp [thin, h.not_ge]) route le_rfl (by rw [pow_succ]; omega) with a | a
        · exact a
        · exact a.more (by rw [pow_succ]; omega)

public theorem solution (n : ℕ) :
    IsLeast {k | Blocks n k} (2 ^ (n + 1) - 1) := by
  rw [pow_succ']
  constructor
  · let t (i : ℕ) := if i < 2 * 2 ^ n then 1 else 0
    refine ⟨t, 2 * 2 ^ n, fun i hi => by simp [t, hi.not_gt], ?_, ?_⟩
    · rw [show Ioc 0 (2 * 2 ^ n) = Ioc 0 (2 * 2 ^ n - 1) ∪ {2 * 2 ^ n} by
        ext i
        simp
        have : 0 < 2 ^ n := by positivity
        omega, sum_union (by simp)]
      have e : (∑ i ∈ Ioc 0 (2 * 2 ^ n - 1), t i) = ∑ _i ∈ Ioc 0 (2 * 2 ^ n - 1), 1 := by
        apply sum_congr rfl
        intro i hi
        have := (mem_Ioc.mp hi).2
        have : 0 < 2 ^ n := by positivity
        simp [t, show i < 2 * 2 ^ n by omega]
      simp [e, t]
    · intro h
      have := barrier h (fun i hi => by simp [t, hi])
      omega
  · rintro k ⟨t, L, safe, rfl, h⟩
    by_contra! e
    exact h (escape n t (safe _ le_rfl) 0 (by omega) (by omega))

end Bariz.Turkey.Revenge2024.P6
