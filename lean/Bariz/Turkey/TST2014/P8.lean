module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2014, Problem 8

[Problem on AoPS](https://artofproblemsolving.com/community/c6h580327p3426187)

## Restatement

Let $a_1=-5$, $a_2=-6$ and, for $n\ge2$, let
$$
a_{n+1}=a_n+\left(\prod_{i=1}^{n-1}(ia_i+1)\right)
\big((n^2+n)a_n+2n+1\big).
$$
If a prime $p$ divides $na_n+1$ for some positive integer $n$, prove that
there is an integer $m$ such that $m^2\equiv5\pmod p$.

## Solution

Write $b_n=na_n+1$ and $B_n=b_1\cdots b_n$. The last factor in the recurrence
is $(n+1)b_n+n$, so
$$
a_{n+1}=a_n+nB_{n-1}+(n+1)B_n.
$$
Putting $x_n=(a_n+nB_{n-1})/2$ for $n\ge2$, we get
$x_{n+1}=x_n+(n+1)B_n$. Since $x_2=-7$, these are all integers. Now
$$
x_{n+1}^2-x_n^2=(n+1)B_n\big(2x_n+(n+1)B_n\big)
=(n+1)B_na_{n+1}=B_{n+1}-B_n.
$$
Thus $x_n^2-B_n=x_2^2-B_2=5$. As $p\mid b_n$ implies $p\mid B_n$, we
can take $m=x_n$. For $n=1$, take $m=1$ since $b_1=-4$. $\square$
-/

namespace Bariz.Turkey.TST2014.P8

open Finset

private def B (a : ℕ → ℤ) (n : ℕ) : ℤ := ∏ i ∈ Ico 1 n, (i * a i + 1)

private lemma step (a : ℕ → ℤ) {n : ℕ} (hn : 1 ≤ n) :
    B a (n + 1) = B a n * (n * a n + 1) :=
  prod_Ico_succ_top hn _

/-- Here `B a n` is the product up to, but excluding, the index `n`. -/
public theorem solution (a : ℕ → ℤ) (h₁ : a 1 = -5) (h₂ : a 2 = -6)
    (h : ∀ n : ℕ, 2 ≤ n → a (n + 1) = a n + (∏ i ∈ Ico 1 n, (i * a i + 1)) *
      (((n : ℤ) ^ 2 + n) * a n + 2 * n + 1))
    (n p : ℕ) (hn : 0 < n) (_hp : p.Prime) (hd : (p : ℤ) ∣ n * a n + 1) :
    ∃ m : ℤ, m ^ 2 ≡ 5 [ZMOD p] := by
  rcases Nat.eq_or_lt_of_le (show 1 ≤ n from hn) with heq | hn
  · subst n
    refine ⟨1, Int.modEq_iff_dvd.mpr ?_⟩
    rw [h₁] at hd
    convert Int.dvd_neg.mpr hd using 1
    norm_num
  have inv : ∃ x : ℤ, 2 * x = a n + n * B a n ∧ x ^ 2 = B a (n + 1) + 5 := by
    clear hd
    induction n, hn using Nat.le_induction with
    | base =>
      have e : B a 2 = -4 := by rw [step a (n := 1) le_rfl, h₁]; simp [B]
      refine ⟨-7, ?_, ?_⟩
      · norm_num [e, h₂]
      · rw [step a (n := 2) (by decide), e, h₂]
        norm_num
    | succ n hn ih =>
      obtain ⟨x, hx, he⟩ := ih (by omega)
      have nextTerm : a (n + 1) = 2 * x + (n + 1) * B a (n + 1) := by
        rw [hx, step a (by omega), h n (by omega)]
        unfold B
        ring
      refine ⟨x + (n + 1) * B a (n + 1), ?_, ?_⟩
      · rw [nextTerm, Nat.cast_add, Nat.cast_one]
        ring
      · rw [step a (n := n + 1) (by omega), nextTerm, Nat.cast_add, Nat.cast_one]
        linarith only [he]
  obtain ⟨x, _, he⟩ := inv
  refine ⟨x, Int.modEq_iff_dvd.mpr ?_⟩
  rw [he, step a (by omega), show ∀ z : ℤ, 5 - (z + 5) = -z by intro z; ring]
  exact Int.dvd_neg.mpr (dvd_mul_of_dvd_right hd _)

end Bariz.Turkey.TST2014.P8
