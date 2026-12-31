module

public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.Tactic.Linarith

/-!
# Turkey Team Selection Test 2012, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h471786p2641345)

## Restatement

A positive integer $n$ is called good if every positive integer of the form
$$
n^2(x_1^2+\cdots+x_n^2),\qquad x_1,\ldots,x_n\in\mathbb Z,
$$
can be written as $y_1^2+\cdots+y_n^2$ with integers $y_i$ such that
$n\nmid y_i$ for every $i$. Find all good numbers.

## Solution

**Answer.** All positive integers except $1,2,4$.

Put $s=\sum x_i^2$ and $X=\sum x_i$. Taking $y_i=2X-nx_i$ gives
$$
\sum y_i^2=4nX^2-4nX^2+n^2s=n^2s.
$$
This works whenever $n\nmid 2X$. Changing the sign of $x_i$ changes $2X$
by $4x_i$, so it suffices to have $n\nmid 4x_i$ for some $i$.

For $n\ge5$, write $s-1$ as a sum of four squares by Lagrange's theorem.
Adjoining $1$ and enough zeros gives a representation of $s$ with $x_1=1$.

For $n=3$, use strong induction on $s$. If some $x_i$ is not divisible by
$3$, we are done. Otherwise $s/9$ is a smaller positive sum of three squares.
By induction, $9(s/9)=s$ can therefore be written as a sum of three squares
with none of the three integers divisible by $3$. Apply the same construction
to this new representation.

Clearly $1$ fails. For $n=2$, the number $4$ is not a sum of two odd
squares modulo $4$. For $n=4$, take $64=4^2(2^2+0^2+0^2+0^2)$. Each square
would be $1$ or $4$ modulo $8$, so all four must be $4$ modulo $8$.
But the square of an integer congruent to $2$ modulo $4$ is $4$ modulo
$32$, giving a sum of $16$ modulo $32$, a contradiction. $\square$
-/

namespace Bariz.Turkey.TST2012.P5

@[expose] public def Good (n : ℕ) : Prop :=
  ∀ x : Fin n → ℤ, 0 < ∑ i, x i ^ 2 →
    ∃ y : Fin n → ℤ, (∑ i, y i ^ 2) = (n : ℤ) ^ 2 * ∑ i, x i ^ 2 ∧ ∀ i, ¬ (n : ℤ) ∣ y i

private lemma reflect {n : ℕ} (x : Fin n → ℤ) (h : ¬ (n : ℤ) ∣ 2 * ∑ i, x i) :
    ∃ y : Fin n → ℤ, (∑ i, y i ^ 2) = (n : ℤ) ^ 2 * ∑ i, x i ^ 2 ∧ ∀ i, ¬ (n : ℤ) ∣ y i := by
  let X := ∑ i, x i
  refine ⟨fun i => 2 * X - n * x i, ?_, ?_⟩
  · have expand (i : Fin n) : (2 * X - n * x i) ^ 2 =
        4 * X ^ 2 - 4 * X * n * x i + (n : ℤ) ^ 2 * x i ^ 2 := by ring
    simp_rw [expand, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold X
    ring
  · intro i hi
    exact h (by simpa using dvd_add hi (dvd_mul_right (n : ℤ) (x i)))

private lemma changeSign {n : ℕ} (x : Fin n → ℤ) (j : Fin n)
    (hj : ¬ (n : ℤ) ∣ 4 * x j) :
    ∃ y : Fin n → ℤ, (∑ i, y i ^ 2) = (n : ℤ) ^ 2 * ∑ i, x i ^ 2 ∧ ∀ i, ¬ (n : ℤ) ∣ y i := by
  by_cases h : (n : ℤ) ∣ 2 * ∑ i, x i
  · let z (i : Fin n) := x i - if i = j then 2 * x j else 0
    have hz : ¬ (n : ℤ) ∣ 2 * ∑ i, z i := by
      intro hd
      have d := dvd_sub h hd
      have e : 2 * (∑ i, x i) - 2 * (∑ i, z i) = 4 * x j := by
        simp [z, Finset.sum_sub_distrib]
        ring
      exact hj (e ▸ d)
    have eq (i : Fin n) : z i ^ 2 = x i ^ 2 := by
      by_cases he : i = j
      · subst i
        simp [z]
        ring
      · simp [z, he]
    simpa only [eq] using reflect z hz
  · exact reflect x h

private lemma large {n : ℕ} (hn : 5 ≤ n) : Good n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  intro x hx
  obtain ⟨a, b, c, d, h⟩ := Nat.sum_four_squares ((∑ i, x i ^ 2) - 1).toNat
  have ht : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 + (d : ℤ) ^ 2 =
      (∑ i, x i ^ 2) - 1 := by
    rw [← Int.toNat_of_nonneg (by omega : 0 ≤ (∑ i, x i ^ 2) - 1), ← h]
    push_cast
    rfl
  let z := Fin.append ![(1 : ℤ), a, b, c, d] (fun _ : Fin k => (0 : ℤ))
  have hz : (∑ i, z i ^ 2) = ∑ i, x i ^ 2 := by
    rw [Fin.sum_univ_add]
    norm_num [z, Fin.sum_univ_five]
    linarith
  have h₀ : ¬ ((5 + k : ℕ) : ℤ) ∣ 4 * z (Fin.castAdd k 0) := by
    rw [show z (Fin.castAdd k 0) = 1 by simp [z], mul_one]
    intro hd
    have := Int.le_of_dvd (by decide : (0 : ℤ) < 4) hd
    omega
  simpa only [hz] using changeSign z (Fin.castAdd k 0) h₀

private lemma three : Good 3 := by
  intro x hx
  generalize hs : (∑ i, x i ^ 2).toNat = s
  induction s using Nat.strong_induction_on generalizing x with
  | ind s ih =>
    by_cases h : ∀ i, (3 : ℤ) ∣ x i
    · choose z hz using h
      have he : (∑ i, x i ^ 2) = 9 * ∑ i, z i ^ 2 := by
        simp_rw [hz, mul_pow, ← Finset.mul_sum]
        norm_num
      obtain ⟨w, hw, hw'⟩ := ih (∑ i, z i ^ 2).toNat (by omega) z (by omega) rfl
      have eq : (∑ i, w i ^ 2) = ∑ i, x i ^ 2 := by norm_num at hw; omega
      have nd := hw' 0
      have hn : ¬ ((3 : ℕ) : ℤ) ∣ 4 * w 0 := by norm_num at nd ⊢; omega
      simpa only [eq] using changeSign w 0 hn
    · push Not at h
      obtain ⟨j, hj⟩ := h
      exact changeSign x j (by norm_num; omega)

private lemma residue (x : ℤ) (hx : ¬ 4 ∣ x) : x ^ 2 % 8 = 1 ∨ x ^ 2 % 32 = 4 := by
  let k := x / 8
  have he : x = 8 * k + x % 8 := by unfold k; omega
  have hr : x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 6 ∨ x % 8 = 7 := by
    omega
  rw [← show (8 * k + x % 8) ^ 2 = x ^ 2 from congrArg (· ^ 2) he.symm]
  rcases hr with h | h | h | h | h | h <;> rw [h] <;> ring_nf <;> omega

private lemma small {n : ℕ} (hn : n = 1 ∨ n = 2 ∨ n = 4) : ¬ Good n := by
  intro hg
  rcases hn with rfl | rfl | rfl
  · obtain ⟨y, _, h⟩ := hg (fun _ => 1) (by norm_num)
    simpa using h 0
  · obtain ⟨y, he, h⟩ := hg ![1, 0] (by norm_num [Fin.sum_univ_two])
    norm_num [Fin.sum_univ_two] at he
    have r (i : Fin 2) : y i ^ 2 % 4 = 1 := by
      have hi := h i
      have heq : y i ^ 2 % 4 = (y i % 4) ^ 2 % 4 := by rw [sq, sq, Int.mul_emod]
      have : y i % 4 = 1 ∨ y i % 4 = 3 := by omega
      rw [heq]
      rcases this with h1 | h1 <;> rw [h1] <;> decide
    have := r 0
    have := r 1
    omega
  · obtain ⟨y, he, h⟩ := hg ![2, 0, 0, 0] (by norm_num [Fin.sum_univ_four])
    norm_num [Fin.sum_univ_four] at he
    have r (i : Fin 4) := residue (y i) (h i)
    have := r 0
    have := r 1
    have := r 2
    have := r 3
    omega

public theorem solution {n : ℕ} (hn : 0 < n) :
    Good n ↔ n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 4 := by
  constructor
  · intro h
    exact ⟨fun h1 => small (.inl h1) h, fun h2 => small (.inr (.inl h2)) h,
      fun h4 => small (.inr (.inr h4)) h⟩
  · intro h
    rcases show n = 3 ∨ 5 ≤ n by omega with rfl | h5
    · exact three
    · exact large h5

end Bariz.Turkey.TST2012.P5
