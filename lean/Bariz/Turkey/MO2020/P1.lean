module

public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Choose

/-!
# Turkey Mathematical Olympiad 2020, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2479392p20801982)

## Restatement

Let $n>1$ be an integer. Find the least $k$ such that every $k$-element
subset of $\{1,2,\ldots,n^2\}$ contains two distinct elements $x,y$ with
$x^2\mid y$.

## Solution

**Answer.** $n^2-n+1$.

The set $\{n+1,\ldots,n^2\}$ contains no such pair since even its smallest
element has square greater than $n^2$.

Now choose $n^2-n+1$ numbers. If we choose $1$, we can pair it with
any other chosen number. Otherwise, starting from each chosen number,
keep squaring until we first exceed $n$. The result is at most $n^2$,
so two different chosen numbers give the same result. Thus
$$
x^{2^i}=y^{2^j}
$$
for some $i>j$, after interchanging $x,y$ if necessary. Taking the
$2^j$-th root gives $y=x^{2^{i-j}}$, so $x^2\mid y$.

The same answer holds if we allow $x=y$, since the first example rules
out such pairs too. $\square$
-/

namespace Bariz.Turkey.MO2020.P1

open Finset

private lemma finish {n x : ℕ} (hx : 1 < x) (le : x ≤ n ^ 2) :
    ∃ j : ℕ, x ^ (2 ^ j) ∈ Ioc n (n ^ 2) := by
  by_cases h : n < x
  · exact ⟨0, by simpa using mem_Ioc.mpr ⟨h, le⟩⟩
  have step : x < x ^ 2 := by nlinarith
  have sq := Nat.pow_le_pow_left (le_of_not_gt h) 2
  obtain ⟨j, hj⟩ := finish (hx.trans step) sq
  exact ⟨j + 1, by rw [pow_succ' 2 j, pow_mul]; exact hj⟩
termination_by n ^ 2 - x
decreasing_by omega

private lemma collision {x y i j : ℕ} (lt : j < i)
    (e : x ^ (2 ^ i) = y ^ (2 ^ j)) : x ^ 2 ∣ y := by
  rw [show i = (i - j) + j by omega, pow_add, pow_mul] at e
  have eq := (Nat.pow_left_inj (Nat.two_pow_pos j).ne').mp e
  rw [← eq]
  apply pow_dvd_pow
  rw [show i - j = (i - j - 1) + 1 by omega, pow_succ]
  have := Nat.two_pow_pos (i - j - 1)
  omega

/-- The example works even if the two chosen numbers may coincide. -/
private lemma lower {n k : ℕ} (hn : 1 < n)
    (hk : ∀ S : Finset ℕ, S ⊆ Icc 1 (n ^ 2) → S.card = k →
      ∃ x ∈ S, ∃ y ∈ S, x ^ 2 ∣ y) : n ^ 2 - n + 1 ≤ k := by
  by_contra! le
  have sq : n < n ^ 2 := by nlinarith
  have sub : Ioc n (n + k) ⊆ Icc 1 (n ^ 2) := by
    intro t ht
    rw [mem_Ioc] at ht
    rw [mem_Icc]
    omega
  obtain ⟨x, hx, y, hy, dvd⟩ := hk _ sub (by simp)
  rw [mem_Ioc] at hx hy
  have := Nat.le_of_dvd (by omega) dvd
  have : y ≤ n ^ 2 := by omega
  nlinarith [hx.1]

public theorem solution {n : ℕ} (hn : 1 < n) :
    IsLeast {k | ∀ S : Finset ℕ, S ⊆ Icc 1 (n ^ 2) → S.card = k →
      ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ x ^ 2 ∣ y} (n ^ 2 - n + 1) := by
  have sq : n < n ^ 2 := by nlinarith
  constructor
  · intro S sub size
    by_cases h : 1 ∈ S
    · obtain ⟨y, hy, ne⟩ := exists_mem_ne (show 1 < S.card by omega) 1
      exact ⟨1, h, y, hy, ne.symm, by simp⟩
    have land (x : ℕ) (hx : x ∈ S) : ∃ j : ℕ, x ^ (2 ^ j) ∈ Ioc n (n ^ 2) := by
      obtain ⟨lb, ub⟩ := mem_Icc.mp (sub hx)
      have ne : x ≠ 1 := fun e => h (e ▸ hx)
      exact finish (by omega) ub
    choose! j hj using land
    have small : (Ioc n (n ^ 2)).card < S.card := by rw [Nat.card_Ioc, size]; omega
    obtain ⟨x, hx, y, hy, ne, e⟩ :=
      exists_ne_map_eq_of_card_lt_of_maps_to small (f := fun x => x ^ (2 ^ j x)) hj
    change x ^ (2 ^ j x) = y ^ (2 ^ j y) at e
    rcases lt_trichotomy (j x) (j y) with lt | eq | gt
    · exact ⟨y, hy, x, hx, ne.symm, collision lt e.symm⟩
    · rw [eq] at e
      exact (ne ((Nat.pow_left_inj (Nat.two_pow_pos _).ne').mp e)).elim
    · exact ⟨x, hx, y, hy, ne, collision gt e⟩
  · intro k hk
    apply lower hn
    intro S sub size
    obtain ⟨x, hx, y, hy, _, dvd⟩ := hk S sub size
    exact ⟨x, hx, y, hy, dvd⟩

public theorem allowing_equal {n : ℕ} (hn : 1 < n) :
    IsLeast {k | ∀ S : Finset ℕ, S ⊆ Icc 1 (n ^ 2) → S.card = k →
      ∃ x ∈ S, ∃ y ∈ S, x ^ 2 ∣ y} (n ^ 2 - n + 1) := by
  refine ⟨?_, fun _ hk => lower hn hk⟩
  intro S sub size
  obtain ⟨x, hx, y, hy, _, dvd⟩ := (solution hn).1 S sub size
  exact ⟨x, hx, y, hy, dvd⟩

end Bariz.Turkey.MO2020.P1
