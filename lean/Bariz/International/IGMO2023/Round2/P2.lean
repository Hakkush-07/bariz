module

public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Order.Bounds.Defs

import Mathlib.Data.List.Prime
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.IntervalCases

/-!
# IGMO 2023, Round 2, Problem 2

Proposed by Hakan Karakuş.
[Problem on AoPS](https://artofproblemsolving.com/community/c6h3218316p29446325) ·
[Author's version](https://hakan-karakus.com/problems#2023-igmo-p2)

Let $f(n)$ be the product of the nonzero decimal digits of $n$, with $f(0)=1$,
and put $s(n)=\sum_{i=0}^n f(i)$. Find the greatest positive integer $k$ such that
for every nonnegative integer $n$,
$$
10^{2023}\mid n+1 \implies k\mid s(n).
$$
The author's version asks for the same maximum with an equivalence.

## Solution

Both answers are $46^{2023}$. In fact, for every $t\ge 0$,
$$
10^t\mid n+1 \iff 23^t\mid s(n) \iff 46^t\mid s(n).
$$

Write $S(m)=\sum_{0\le i<m} f(i)$, so $s(n)=S(n+1)$. Appending a digit $d$
multiplies the product by $w(d)$, where $w(0)=1$ and $w(d)=d$ for $d>0$.
The ten numbers from $10x$ to $10x+9$ therefore contribute
$(1+1+2+\cdots+9)f(x)=46f(x)$. Summing complete blocks gives
$$
S(10x)=46S(x),\qquad S(10^t x)=46^t S(x).
$$
Thus $10^t\mid m$ implies $46^t\mid S(m)$, which implies $23^t\mid S(m)$.

For the converse, write $m=10x+r$ with $0\le r<10$. Then
$$
S(m)=46S(x)+f(x)\sum_{d=0}^{r-1}w(d).
$$
For $r=1,\ldots,9$ the last sum takes the values $1,2,4,7,11,16,22,29,37$.
None is divisible by $23$, and neither is $f(x)$ since $23$ is prime and
larger than every digit. Hence $23\mid S(m)$ forces $r=0$.
If $23^{t+1}\mid S(m)=2\cdot23S(x)$, then $23^t\mid S(x)$.
Induction gives $10^t\mid x$, so $10^{t+1}\mid m$.

Finally $s(10^t-1)=S(10^t)=46^t S(1)=46^t$. Any admissible $k$ must divide
this value, proving maximality in both versions.
-/

open Finset

namespace Bariz.International.IGMO2023.Round2.P2

/-- The empty product gives f(0) = 1. -/
@[expose] public def f (n : ℕ) : ℕ :=
  ((Nat.digits 10 n).filter (· != 0)).prod

/-- The sum of the first m terms, starting with f(0). -/
@[expose] public def S (m : ℕ) : ℕ := ∑ i ∈ range m, f i

@[expose] public def s (n : ℕ) : ℕ := S (n + 1)

/-! ### Blocks of ten consecutive terms -/

def weight (d : ℕ) : ℕ := if d = 0 then 1 else d

def weightSum (r : ℕ) : ℕ := ∑ d ∈ range r, weight d

variable {d m r : ℕ}

lemma prime23 : Nat.Prime 23 := by decide

lemma append_digit (x : ℕ) (hd : d < 10) : f (10 * x + d) = f x * weight d := by
  by_cases both : d = 0 ∧ x = 0
  · simp [both.1, both.2, weight]
  rw [add_comm, f, Nat.digits_add 10 (by decide) d x hd (by omega)]
  by_cases zero : d = 0 <;> simp [f, weight, zero, mul_comm]

/-- No nonzero decimal digit contributes a factor of 23. -/
lemma product_not_divisible (x : ℕ) : ¬ 23 ∣ f x := by
  apply (Nat.prime_iff.mp prime23).not_dvd_prod
  intro d hd dvd
  obtain ⟨mem, ne⟩ := List.mem_filter.mp hd
  have lt : d < 10 := Nat.digits_lt_base (by decide) mem
  have pos := Nat.pos_of_ne_zero (bne_iff_ne.mp ne)
  exact (Nat.le_of_dvd pos dvd).not_gt (by omega)

lemma full_sum : weightSum 10 = 46 := by decide

lemma partial_sum (pos : 0 < r) (lt : r < 10) : ¬ 23 ∣ weightSum r := by
  interval_cases r <;> decide

/-- Add the first r terms of the next block. -/
lemma partial_block (x : ℕ) (hr : r ≤ 10) :
    S (10 * x + r) = S (10 * x) + f x * weightSum r := by
  rw [S, sum_range_add, weightSum, mul_sum]
  exact congrArg (S (10 * x) + ·) (sum_congr rfl fun d hd =>
    append_digit x ((mem_range.mp hd).trans_le hr))

lemma full_blocks (x : ℕ) : S (10 * x) = 46 * S x := by
  induction x with
  | zero => simp [S]
  | succ x ih =>
    rw [Nat.mul_succ, partial_block x le_rfl, full_sum, ih,
      show S (x + 1) = S x + f x from sum_range_succ f x, mul_add, mul_comm (f x)]

lemma scale (t x : ℕ) : S (10 ^ t * x) = 46 ^ t * S x := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', pow_succ' 46, mul_assoc, full_blocks, ih, mul_assoc]

/-! ### Detecting complete blocks modulo 23 -/

lemma ten_of_dvd (h : 23 ∣ S m) : 10 ∣ m := by
  have lt := Nat.mod_lt m (by decide : 0 < 10)
  have split := partial_block (m / 10) lt.le
  rw [Nat.div_add_mod, full_blocks] at split
  have full : 23 ∣ 46 * S (m / 10) := dvd_mul_of_dvd_left (by decide) _
  rw [split, ← Nat.dvd_add_iff_right full, prime23.dvd_mul] at h
  rw [Nat.dvd_iff_mod_eq_zero]
  by_contra ne
  exact partial_sum (Nat.pos_of_ne_zero ne) lt (h.resolve_left (product_not_divisible _))

/-- Divide the number of terms by ten and cancel a factor of 23 at each step. -/
lemma remove_blocks (t : ℕ) (h : 23 ^ t ∣ S m) : 10 ^ t ∣ m := by
  induction t generalizing m with
  | zero => simp
  | succ t ih =>
    obtain ⟨x, rfl⟩ := ten_of_dvd ((dvd_pow_self 23 (Nat.succ_ne_zero t)).trans h)
    rw [full_blocks, show 46 = 23 * 2 by decide, mul_assoc, pow_succ',
      Nat.mul_dvd_mul_iff_left (by decide : 0 < 23)] at h
    have coprime : (23 ^ t).Coprime 2 := (show Nat.Coprime 23 2 by decide).pow_left t
    rw [pow_succ', Nat.mul_dvd_mul_iff_left (by decide : 0 < 10)]
    exact ih (coprime.dvd_of_dvd_mul_left h)

lemma complete_blocks {t : ℕ} (h : 10 ^ t ∣ m) : 46 ^ t ∣ S m := by
  obtain ⟨x, rfl⟩ := h
  rw [scale]
  exact dvd_mul_right _ _

/-- Counting trailing nines only needs the odd prime factor of 46. -/
public theorem divisibility_23 (t n : ℕ) : 10 ^ t ∣ n + 1 ↔ 23 ^ t ∣ s n := by
  refine ⟨fun h => ?_, fun h => remove_blocks t h⟩
  exact (pow_dvd_pow_of_dvd (by decide : 23 ∣ 46) t).trans (complete_blocks h)

public theorem divisibility (t n : ℕ) : 10 ^ t ∣ n + 1 ↔ 46 ^ t ∣ s n := by
  refine ⟨fun h => complete_blocks h, fun h => ?_⟩
  exact (divisibility_23 t n).mpr ((pow_dvd_pow_of_dvd (by decide : 23 ∣ 46) t).trans h)

/-! ### Sharpness -/

/-- The first admissible input consists of t nines and gives exactly 46^t. -/
lemma first_value (t : ℕ) : s (10 ^ t - 1) = 46 ^ t := by
  have one : S 1 = 1 := by simp [S, f]
  change S (10 ^ t - 1 + 1) = _
  rw [Nat.sub_add_cancel (Nat.pow_pos (by decide : 0 < 10))]
  simpa only [mul_one, one] using scale t 1

public theorem maximum (t : ℕ) :
    IsGreatest {k : ℕ | 0 < k ∧ ∀ n : ℕ, 10 ^ t ∣ n + 1 → k ∣ s n} (46 ^ t) := by
  refine ⟨⟨Nat.pow_pos (by decide), fun n => (divisibility t n).mp⟩, ?_⟩
  rintro k ⟨_, works⟩
  have at_nines := works (10 ^ t - 1) (by
    rw [Nat.sub_add_cancel (Nat.pow_pos (by decide : 0 < 10))])
  rw [first_value] at at_nines
  exact Nat.le_of_dvd (Nat.pow_pos (by decide)) at_nines

/-- Requiring the converse as well leaves the maximum unchanged. -/
public theorem maximum_with_converse (t : ℕ) :
    IsGreatest {k : ℕ | 0 < k ∧ ∀ n : ℕ, 10 ^ t ∣ n + 1 ↔ k ∣ s n} (46 ^ t) := by
  refine ⟨⟨Nat.pow_pos (by decide), divisibility t⟩, ?_⟩
  rintro k ⟨pos, works⟩
  exact (maximum t).2 ⟨pos, fun n => (works n).mp⟩

/-- The version on the author's page. -/
public theorem author_version :
    IsGreatest {k : ℕ | 0 < k ∧ ∀ n : ℕ, 10 ^ 2023 ∣ n + 1 ↔ k ∣ s n} (46 ^ 2023) :=
  maximum_with_converse 2023

/-- The original contest version. -/
public theorem solution :
    IsGreatest {k : ℕ | 0 < k ∧ ∀ n : ℕ, 10 ^ 2023 ∣ n + 1 → k ∣ s n} (46 ^ 2023) :=
  maximum 2023

end Bariz.International.IGMO2023.Round2.P2
