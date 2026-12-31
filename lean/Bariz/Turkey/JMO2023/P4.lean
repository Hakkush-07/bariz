module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Order.Bounds.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Turkey Junior Mathematical Olympiad 2023, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3222140p29485863)

## Restatement

Let $x_1,\ldots,x_{31}$ be real numbers. Find the maximum value of
$$
\sum_{i\ne j}\lceil x_ix_j\rceil-30\sum_{i=1}^{31}\lfloor x_i^2\rfloor,
$$
where the first sum is over ordered pairs of distinct indices.
Here $\lceil x\rceil$ is the smallest integer greater than or equal to $x$, and
$\lfloor x\rfloor$ is the greatest integer at most $x$.

## Solution

**Answer.** $1170$.

Consider $n$ numbers and put $u_i=\lfloor x_i^2\rfloor$. Each unordered pair
contributes
$$
2\lceil x_ix_j\rceil-u_i-u_j < 4-(x_i-x_j)^2\le 4.
$$
This is an integer, so it is at most $3$. If $u_i$ and $u_j$ have the same
parity it is even, hence at most $2$.

If $k$ of the $u_i$ are odd, there are $k(n-k)$ pairs of opposite parities.
Thus the sum is at most
$$
2\binom n2+k(n-k)\le n(n-1)+\left\lfloor\frac{n^2}4\right\rfloor.
$$
Take $\lfloor n/2\rfloor$ copies of $1.3$ and the remaining entries equal to
$0.9$. Equal entries contribute $2$ per pair and unequal ones contribute $3$,
so equality holds. For $n=31$ the maximum is $930+240=1170$. $\square$
-/

namespace Bariz.Turkey.JMO2023.P4

open Finset

variable {n : ℕ}

noncomputable section

@[expose] public def score (x : Fin n → ℝ) : ℤ :=
  (∑ i, ∑ j ∈ univ.erase i, ⌈x i * x j⌉) - ((n : ℤ) - 1) * ∑ i, ⌊x i ^ 2⌋

/-- A zero on the diagonal lets us sum over all ordered pairs. -/
def pair (x : Fin n → ℝ) (i j : Fin n) : ℤ :=
  if i = j then 0 else 2 * ⌈x i * x j⌉ - ⌊x i ^ 2⌋ - ⌊x j ^ 2⌋

lemma sum_pair (x : Fin n → ℝ) : ∑ i, ∑ j, pair x i j = 2 * score x := by
  let u (i) := ⌊x i ^ 2⌋
  have row (i) : ∑ j, pair x i j =
      2 * (∑ j ∈ univ.erase i, ⌈x i * x j⌉) - ((n : ℤ) - 1) * u i -
        ((∑ j, u j) - u i) := by
    rw [← sum_erase_add _ _ (mem_univ i), show pair x i i = 0 by simp [pair], add_zero]
    have off : ∀ j ∈ univ.erase i, pair x i j = 2 * ⌈x i * x j⌉ - u i - u j := by
      intro j hj
      simp [pair, u, (mem_erase.mp hj).1.symm]
    rw [sum_congr rfl off, sum_sub_distrib, sum_sub_distrib, ← mul_sum, sum_const,
      nsmul_eq_mul, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin,
      Nat.cast_sub (by have := i.isLt; omega), Nat.cast_one,
      ← sum_erase_add univ u (mem_univ i), add_sub_cancel_right]
  simp_rw [row]
  simp only [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, card_univ,
    Fintype.card_fin, score, u]
  ring

def oddBit (x : ℝ) : ℤ := ⌊x ^ 2⌋ % 2

/-- The last three terms contribute exactly one for opposite parities. -/
def bound (s : Fin n → ℤ) (i j : Fin n) : ℤ :=
  (if i = j then 0 else 2) + s i + s j - 2 * s i * s j

lemma pair_le (x : Fin n → ℝ) (i j : Fin n) :
    pair x i j ≤ bound (fun t => oddBit (x t)) i j := by
  have lt : 2 * ⌈x i * x j⌉ - ⌊x i ^ 2⌋ - ⌊x j ^ 2⌋ < 4 := by
    have h : 2 * (⌈x i * x j⌉ : ℝ) - ⌊x i ^ 2⌋ - ⌊x j ^ 2⌋ < 4 := by
      linarith [Int.ceil_lt_add_one (x i * x j), Int.lt_floor_add_one (x i ^ 2),
        Int.lt_floor_add_one (x j ^ 2), sq_nonneg (x i - x j)]
    exact_mod_cast h
  have bits (k) : oddBit (x k) = 0 ∨ oddBit (x k) = 1 := by unfold oddBit; omega
  simp only [pair, bound]
  rcases bits i with hi | hi <;> rcases bits j with hj | hj <;>
    rw [hi, hj] <;> unfold oddBit at hi hj <;> split <;> try subst j
  all_goals omega

lemma sum_bound (s : Fin n → ℤ) :
    ∑ i, ∑ j, bound s i j =
      2 * ((n : ℤ) * (n - 1) + (∑ i, s i) * (n - ∑ i, s i)) := by
  have row (i : Fin n) : ∑ j : Fin n, (if i = j then (0 : ℤ) else 2) = 2 * (n - 1 : ℤ) := by
    simp_rw [show ∀ j : Fin n, (if i = j then (0 : ℤ) else 2) =
        2 - (if j = i then 2 else 0) by
          intro j
          by_cases h : i = j <;> simp [h, eq_comm]]
    rw [sum_sub_distrib]
    simp
    ring
  simp only [bound, sum_sub_distrib, sum_add_distrib, row, sum_const, nsmul_eq_mul,
    card_univ, Fintype.card_fin, ← mul_sum, ← sum_mul]
  ring

def sample (S : Finset (Fin n)) (i : Fin n) : ℝ := if i ∈ S then 13 / 10 else 9 / 10

lemma sharp (S : Finset (Fin n)) (i j : Fin n) :
    pair (sample S) i j = bound (fun k => if k ∈ S then 1 else 0) i j := by
  by_cases he : i = j
  · subst j
    by_cases hi : i ∈ S <;> norm_num [bound, pair, hi]
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
    norm_num [pair, bound, sample, hi, hj, he]

public theorem maximum (n : ℕ) :
    IsGreatest (Set.range (score (n := n))) ((n : ℤ) * (n - 1) + (n : ℤ) ^ 2 / 4) := by
  constructor
  · obtain ⟨S, _, size⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n)))
      (show n / 2 ≤ _ by simp; omega)
    refine ⟨sample S, ?_⟩
    have eq := sum_pair (sample S)
    simp_rw [sharp] at eq
    rw [sum_bound] at eq
    have count : (∑ i, if i ∈ S then (1 : ℤ) else 0) = ↑(n / 2) := by
      simp [size]
    rw [count] at eq
    have h : (n : ℤ) = 2 * ↑(n / 2) ∨ (n : ℤ) = 2 * ↑(n / 2) + 1 := by omega
    rcases h with h | h <;> rw [h] at eq ⊢ <;> ring_nf at eq ⊢ <;> omega
  · rintro _ ⟨x, rfl⟩
    have h := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => pair_le x i j
    rw [sum_pair, sum_bound] at h
    have sq := sq_nonneg ((n : ℤ) - 2 * ∑ i, oddBit (x i))
    have : 4 * score x ≤ 4 * ((n : ℤ) * (n - 1)) + (n : ℤ) ^ 2 := by linarith
    omega

public theorem solution : IsGreatest (Set.range (score (n := 31))) 1170 := maximum 31

end

end Bariz.Turkey.JMO2023.P4
