module

public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Turkey Junior Mathematical Olympiad 2023, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3222137p29485858)

## Restatement

Let $n$ be a positive integer. There are $n$ red boxes and $n$ white boxes,
all initially empty. The boxes of each colour are numbered from $1$ to $n$.
In each move we put one ball in a red box and one in a white box. In the end,
for each number, either the red box has $6$ more balls than the white one or
the white box has $16$ more balls than the red one. Find all possible values
of $n$.

## Solution

**Answer.** All positive multiples of $11$.

Suppose that the red box has more balls in $k$ pairs. Each move adds one ball
to a red box and one to a white box, so
$$
6k=16(n-k).
$$
Hence $11k=8n$, giving $11\mid n$.

Conversely, let $n=11m$. Put six balls in each of the first $8m$ red boxes
and sixteen balls in each of the remaining $3m$ white boxes. Both totals
are $48m$, so we can simply pair off the balls, one pair per move. $\square$
-/

namespace Bariz.Turkey.JMO2023.P1

open Finset

variable {n : ℕ}

/-- A ball is labeled by its box and its number in that box. Pairing red-box
balls with white-box balls specifies exactly the moves, in any order. -/
@[expose] public def Play (r w : Fin n → ℕ) : Prop :=
  Nonempty ((Σ i, Fin (r i)) ≃ (Σ i, Fin (w i)))

lemma play_iff (r w : Fin n → ℕ) : Play r w ↔ ∑ i, r i = ∑ i, w i := by
  simp [Play, ← Fintype.card_eq, Fintype.card_sigma]

/-- The same counting argument works for any two prescribed differences. -/
public theorem balance (a b : ℕ) :
    (∃ r w : Fin n → ℕ, Play r w ∧ ∀ i, r i = w i + a ∨ w i = r i + b) ↔
      ∃ k ≤ n, a * k = b * (n - k) := by
  constructor
  · rintro ⟨r, w, play, gap⟩
    let S := univ.filter fun i => r i = w i + a
    refine ⟨S.card, by simpa using S.card_le_univ, ?_⟩
    have split (i) : r i + (if i ∈ Sᶜ then b else 0) = w i + (if i ∈ S then a else 0) := by
      have h := gap i
      simp only [S, mem_compl, mem_filter, mem_univ, true_and]
      split_ifs <;> omega
    have h := sum_congr (s₁ := univ) rfl (fun i _ => split i)
    simp only [sum_add_distrib, (play_iff r w).mp play, add_right_inj,
      ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, Nat.nsmul_eq_mul,
      card_compl, Fintype.card_fin] at h
    simpa only [Nat.mul_comm] using h.symm
  · rintro ⟨k, hk, eq⟩
    obtain ⟨S, _, size⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (by simpa using hk)
    refine ⟨fun i => if i ∈ S then a else 0, fun i => if i ∈ Sᶜ then b else 0, ?_, ?_⟩
    · rw [play_iff]
      simp only [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, Nat.nsmul_eq_mul,
        card_compl, Fintype.card_fin, size]
      simpa only [Nat.mul_comm] using eq
    · intro i
      by_cases h : i ∈ S <;> simp [h]

public theorem solution (n : ℕ) :
    (∃ r w : Fin n → ℕ, Play r w ∧ ∀ i, r i = w i + 6 ∨ w i = r i + 16) ↔ 11 ∣ n := by
  rw [balance]
  constructor
  · rintro ⟨k, hk, eq⟩
    omega
  · rintro ⟨m, rfl⟩
    exact ⟨8 * m, by omega, by omega⟩

end Bariz.Turkey.JMO2023.P1
