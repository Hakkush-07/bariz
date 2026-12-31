module

public import Mathlib.NumberTheory.Divisors

import Mathlib.Data.Finset.NatDivisors
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.PrimeFin
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.IntervalCases

/-!
# Turkey Team Selection Test 2024, Problem 7

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3279870p30201262)

## Restatement

Let $r\ge 2$ be an integer. Each positive integer is painted in one of $r$ colors.
For every positive integer $n$ and any two colors, the numbers of positive
divisors of $n$ painted in those colors differ by at most one. Find all
possible values of $r$.

## Solution

**Answer.** $2$ and $3$.

Two distinct primes $p,q$ have the same color. Among the four divisors of $pq$
this color occurs at least twice, so there can be at most three colors.

For $r=2,3$, color $d$ according to $\Omega(d)\pmod r$, where $\Omega$ counts
prime factors with multiplicity. Fix two colors. Give a divisor score $1$ if
it has the first color, $-1$ if it has the second, and $0$ otherwise.

We prove by induction on the number of distinct prime factors of $n$ that the
total score is in $\{-1,0,1\}$, even if we shift all colors by the same amount.
This is clear for $n=1$.

Write $n=p^k m$ with $p\nmid m$. The divisors split into $k+1$ groups
$p^i d$ with $d\mid m$, for $i=0,\ldots,k$. Each group is a copy of the
divisors of $m$ with the colors shifted by $i$, so its score has absolute
value at most one. Every $r$ consecutive groups have total score zero, since
each $d$ runs through all colors.

Remove blocks of $r$ groups. There are at most two groups left. If two
remain, then $r=3$ and their combined score is the negative of the score
of the next group. In all cases the required bound follows. $\square$
-/

namespace Bariz.Turkey.TST2024.P7

open Finset ArithmeticFunction

variable {r : ℕ}

@[expose] public def count (color : ℕ → Fin r) (n : ℕ) (a : Fin r) : ℕ :=
  (n.divisors.filter fun d => color d = a).card

/-- Quantifying over ordered color pairs includes both directions. -/
@[expose] public def Balanced (color : ℕ → Fin r) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ a b : Fin r, count color n a ≤ count color n b + 1

lemma at_most_three (color : ℕ → Fin r) (h : Balanced color) : r ≤ 3 := by
  obtain ⟨⟨p, hp⟩, ⟨q, hq⟩, ne, eq⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun p : Nat.Primes => color p.val)
  have pq : p ≠ q := fun e => ne (Subtype.ext e)
  change color p = color q at eq
  have cop := (Nat.coprime_primes hp hq).mpr pq
  have pos := Nat.mul_pos hp.pos hq.pos
  have size : (p * q).divisors.card = 4 := by
    rw [cop.card_divisors_mul, hp.divisors, hq.divisors]
    simp [hp.ne_one.symm, hq.ne_one.symm]
  have left : p ∈ (p * q).divisors := Nat.mem_divisors.mpr ⟨dvd_mul_right _ _, pos.ne'⟩
  have right : q ∈ (p * q).divisors := Nat.mem_divisors.mpr ⟨dvd_mul_left _ _, pos.ne'⟩
  have twice : 2 ≤ count color (p * q) (color q) := by
    rw [show 2 = ({p, q} : Finset ℕ).card by simp [pq]]
    exact card_le_card (by simp [subset_iff, hp.ne_zero, hq.ne_zero, eq])
  have onto : (p * q).divisors.image color = univ := by
    apply eq_univ_of_forall
    intro b
    have hb := h _ pos (color q) b
    obtain ⟨d, hd⟩ := card_pos.mp (show 0 < count color (p * q) b by omega)
    exact mem_image.mpr ⟨d, mem_filter.mp hd⟩
  have lt : ((p * q).divisors.image color).card < (p * q).divisors.card := by
    exact lt_of_le_of_ne card_image_le fun e => pq (card_image_iff.mp e left right eq)
  rw [onto, card_univ, Fintype.card_fin] at lt
  omega

/-- Every full block cancels. A shorter block has length 0, 1, or r-1. -/
lemma prefix_bound (hr : r = 2 ∨ r = 3) (f : ℕ → ℤ)
    (small : ∀ i, |f i| ≤ 1) (block : ∀ i, ∑ j ∈ range r, f (i + j) = 0) (k : ℕ) :
    |∑ j ∈ range k, f j| ≤ 1 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases le : r ≤ k
    · have e : (∑ j ∈ range k, f j) = ∑ j ∈ range (k - r), f j := by
        calc
          _ = ∑ j ∈ range (k - r + r), f j := by rw [Nat.sub_add_cancel le]
          _ = _ := by rw [sum_range_add, block, add_zero]
      rw [e]
      exact ih _ (by omega)
    rcases show k = 0 ∨ k = 1 ∨ k + 1 = r by omega with rfl | rfl | eq
    · simp
    · simpa using small 0
    · have b : ∑ j ∈ range (k + 1), f j = 0 := by simpa [eq] using block 0
      rw [sum_range_succ] at b
      rw [eq_neg_of_add_eq_zero_left b, abs_neg]
      exact small k

def mark (a : Fin r) (i : ℕ) : ℤ := if i % r = a.val then 1 else 0

lemma once (hr : r = 2 ∨ r = 3) (a : Fin r) (i : ℕ) :
    ∑ j ∈ range r, mark a (i + j) = 1 := by
  rcases hr with rfl | rfl <;>
    simp only [sum_range_succ, sum_range_zero, zero_add, add_zero, mark] <;>
    split_ifs <;> omega

def score (a b : Fin r) (n i : ℕ) : ℤ :=
  ∑ d ∈ n.divisors, (mark a (i + cardFactors d) - mark b (i + cardFactors d))

lemma block_zero (hr : r = 2 ∨ r = 3) (a b : Fin r) (n i : ℕ) :
    ∑ j ∈ range r, score a b n (i + j) = 0 := by
  unfold score
  rw [sum_comm]
  refine sum_eq_zero fun d _ => ?_
  simp only [add_right_comm i _ (cardFactors d), sum_sub_distrib, once hr, sub_self]

lemma groups (a b : Fin r) (i m p k : ℕ) (hp : p.Prime) (h : ¬p ∣ m) :
    score a b (p ^ k * m) i = ∑ j ∈ range (k + 1), score a b m (i + j) := by
  let F (d : ℕ) := mark a (i + cardFactors d) - mark b (i + cardFactors d)
  have cop := (hp.coprime_iff_not_dvd.mpr h).pow_left k
  have mul : (p ^ k * m).divisors =
      ((p ^ k).divisors ×ˢ m.divisors).image (fun z => z.1 * z.2) := by
    rw [← Finset.mul_def, Nat.divisors_mul]
  change ∑ d ∈ (p ^ k * m).divisors, F d = _
  rw [mul, sum_image cop.mul_injOn_divisors, sum_product, Nat.sum_divisors_prime_pow hp]
  refine sum_congr rfl fun j _ => sum_congr rfl fun d hd => ?_
  have ne := (Nat.pos_of_mem_divisors hd).ne'
  simp only [F, cardFactors_mul (pow_ne_zero j hp.ne_zero) ne, cardFactors_apply_prime_pow hp,
    add_assoc]

lemma total (hr : r = 2 ∨ r = 3) (a b : Fin r) (n : ℕ) :
    ∀ i, |score a b n i| ≤ 1 := by
  induction n using Nat.recOnPrimePow with
  | zero => simp [score]
  | one =>
    intro i
    simp only [score, Nat.divisors_one, sum_singleton, mark]
    split_ifs <;> decide
  | prime_pow_mul m p k hp h _ ih =>
    intro i
    rw [groups a b i m p k hp h]
    exact prefix_bound hr (fun j => score a b m (i + j)) (fun j => ih _)
      (fun t => by simpa only [add_assoc] using block_zero hr a b m (i + t)) _

lemma construction (hr : r = 2 ∨ r = 3) : ∃ color : ℕ → Fin r, Balanced color := by
  let color (d : ℕ) : Fin r := ⟨cardFactors d % r, Nat.mod_lt _ (by omega)⟩
  refine ⟨color, fun n _ a b => ?_⟩
  have tally (c : Fin r) :
      (∑ d ∈ n.divisors, mark c (0 + cardFactors d)) = (count color n c : ℤ) := by
    simp only [count, mark, zero_add, color, Fin.ext_iff]
    rw [← sum_filter]
    simp
  have le := (abs_le.mp (total hr a b n 0)).2
  rw [score, sum_sub_distrib, tally, tally] at le
  omega

public theorem solution (r : ℕ) (hr : 2 ≤ r) :
    (∃ color : ℕ → Fin r, Balanced color) ↔ r = 2 ∨ r = 3 := by
  refine ⟨?_, construction⟩
  rintro ⟨color, h⟩
  have := at_most_three color h
  omega

end Bariz.Turkey.TST2024.P7
