module

public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Bounds.Defs
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Turkey Junior Mathematical Olympiad 2020, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2476057p20756209)

## Restatement

A pair of distinct positive integers $(m,n)$ is special if
$\frac{17m+43n}{m-n}$ is an integer. What is the largest number of
elements we can choose from $\{1,2,\ldots,2021\}$ so that no two of
them form a special pair?

## Solution

**Answer.** $289$.

Since $17m+43n=17(m-n)+60n$, the pair is special precisely when
$m-n\mid60n$. In particular any two numbers differing by at most $6$
form a special pair.

Divide the first $N$ positive integers into consecutive blocks of seven,
with the last block possibly shorter. We can choose at most one number
per block. Conversely, choose the first number of each block. Then
$m-n$ is divisible by $7$ while $60n$ is not.

Thus the maximum is $\lceil N/7\rceil$, giving $289$ for $N=2021$.
$\square$
-/

namespace Bariz.Turkey.JMO2020.P2

open Finset

@[expose] public def Special (m n : ℕ) : Prop :=
  (m : ℤ) - n ∣ 17 * (m : ℤ) + 43 * n

@[expose] public def Valid (N : ℕ) (S : Finset ℕ) : Prop :=
  S ⊆ Icc 1 N ∧ ∀ m ∈ S, ∀ n ∈ S, m ≠ n → ¬ Special m n

private lemma close {m n : ℕ} (ne : m ≠ n) (left : n ≤ m + 6) (right : m ≤ n + 6) :
    Special m n := by
  have small (d : ℤ) (lo : -6 ≤ d) (hi : d ≤ 6) (nz : d ≠ 0) : d ∣ 60 := by
    interval_cases d <;> norm_num at *
  have dvd := small ((m : ℤ) - n) (by omega) (by omega) (by omega)
  unfold Special
  rw [show 17 * (m : ℤ) + 43 * n = 17 * (m - (n : ℤ)) + 60 * n by omega]
  exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_left dvd _)

public theorem maximum (N : ℕ) :
    IsGreatest {k | ∃ S, Valid N S ∧ S.card = k} ((N + 6) / 7) := by
  let blocks := range ((N + 6) / 7)
  have count : blocks.card = (N + 6) / 7 := card_range _
  constructor
  · refine ⟨blocks.image (fun i => 7 * i + 1), ⟨?_, ?_⟩, ?_⟩
    · intro m hm
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hm
      have := mem_range.mp hi
      rw [mem_Icc]
      omega
    · intro m hm n hn _ bad
      obtain ⟨i, _, rfl⟩ := mem_image.mp hm
      obtain ⟨j, _, rfl⟩ := mem_image.mp hn
      have div : (7 : ℤ) ∣ ((7 * i + 1 : ℕ) : ℤ) - ((7 * j + 1 : ℕ) : ℤ) := by omega
      unfold Special at bad
      have := div.trans bad
      omega
    · exact (card_image_of_injective _ (by intro i j eq; dsimp at eq; omega)).trans count
  · rintro _ ⟨S, ⟨sub, sep⟩, rfl⟩
    rw [← count]
    apply card_le_card_of_injOn (fun i => (i - 1) / 7)
    · intro m hm
      have := mem_Icc.mp (sub hm)
      apply mem_range.mpr
      dsimp
      omega
    · intro m hm n hn eq
      have := mem_Icc.mp (sub hm)
      have := mem_Icc.mp (sub hn)
      dsimp at eq
      by_contra ne
      exact sep m hm n hn ne (close ne (by omega) (by omega))

public theorem solution : IsGreatest {k | ∃ S, Valid 2021 S ∧ S.card = k} 289 :=
  maximum 2021

end Bariz.Turkey.JMO2020.P2
