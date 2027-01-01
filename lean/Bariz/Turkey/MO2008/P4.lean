module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Turkey Mathematical Olympiad 2008, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h242951p1336445)

## Restatement

Let $f:\mathbb Z_{\ge0}\times\mathbb Z\to\mathbb Z$ satisfy
$f(0,0)=f(0,1)=1$ and $f(0,k)=0$ for all other $k$. For $n\ge1$ and
every integer $k$, suppose
$$
f(n,k)=f(n-1,k)+f(n-1,k-2n).
$$
Find $\displaystyle\sum_{k=0}^{\binom{2009}{2}} f(2008,k)$.

## Solution

**Answer.** $2^{2008}$.

By induction $f(n,k)$ counts the subsets of $\{1,2,4,6,\ldots,2n\}$
whose elements sum to $k$. Indeed the two terms correspond to omitting
and including $2n$, respectively.

The sum of all the elements is $n(n+1)+1$. Thus in each complementary
pair of subsets exactly one sum is at most $n(n+1)/2$. This gives
$2^n$ such subsets. Taking $n=2008$ proves the result. $\square$
-/

namespace Bariz.Turkey.MO2008.P4

open Finset

public structure Rules (f : ℕ → ℤ → ℤ) : Prop where
  start : ∀ k, f 0 k = if k = 0 ∨ k = 1 then 1 else 0
  step : ∀ n k, f (n + 1) k = f n k + f n (k - 2 * (n + 1 : ℤ))

/-- Number of subsets of weight at most k. -/
private def total : ℕ → ℤ → ℤ
  | 0, k => if k < 0 then 0 else if k = 0 then 1 else 2
  | n + 1, k => total n k + total n (k - 2 * (n + 1 : ℤ))

private lemma negative (n : ℕ) (k : ℤ) (h : k < 0) : total n k = 0 := by
  induction n generalizing k with
  | zero => simp [total, h]
  | succ n ih => rw [total, ih _ h, ih _ (by omega), add_zero]

private lemma symmetry (n : ℕ) (k : ℤ) :
    total n k + total n (n * (n + 1 : ℤ) - k) = 2 ^ (n + 1) := by
  induction n generalizing k with
  | zero =>
    simp only [total, Nat.cast_zero, zero_mul, zero_sub, zero_add, pow_one]
    split_ifs <;> omega
  | succ n ih =>
    rw [total, total, pow_succ]
    push_cast
    rw [show ((n : ℤ) + 1) * (n + 1 + 1) - k - 2 * (n + 1) = n * (n + 1) - k by ring,
      show ((n : ℤ) + 1) * (n + 1 + 1) - k = n * (n + 1) - (k - 2 * (n + 1)) by ring]
    linarith only [ih k, ih (k - 2 * (n + 1))]

variable {f : ℕ → ℤ → ℤ}

private lemma difference (h : Rules f) (n : ℕ) (k : ℤ) :
    f n k = total n k - total n (k - 1) := by
  induction n generalizing k with
  | zero => rw [h.start, total, total]; split_ifs <;> omega
  | succ n ih =>
    rw [h.step, total, total, ih, ih, sub_right_comm k 1]
    ring

public theorem half (h : Rules f) (n : ℕ) :
    ∑ k ∈ range ((n + 1).choose 2 + 1), f n k = 2 ^ n := by
  let m := (n + 1).choose 2
  have eq : 2 * m = n * (n + 1) := by
    obtain ⟨a, ha⟩ := Nat.even_mul_succ_self n
    unfold m
    rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm (n + 1) n]
    omega
  have cast : 2 * (m : ℤ) = n * (n + 1) := by exact_mod_cast eq
  have sum := sum_range_sub (fun k : ℕ => total n (k - 1)) (m + 1)
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_sub_cancel_right,
    ← difference h, negative n (0 - 1) (by decide), sub_zero] at sum
  have t := symmetry n m
  rw [← cast, show 2 * (m : ℤ) - m = m by ring, pow_succ] at t
  exact sum.trans (by omega)

public theorem solution (f : ℕ → ℤ → ℤ) (h : Rules f) :
    ∑ k ∈ range (Nat.choose 2009 2 + 1), f 2008 k = 2 ^ 2008 :=
  half h 2008

end Bariz.Turkey.MO2008.P4
