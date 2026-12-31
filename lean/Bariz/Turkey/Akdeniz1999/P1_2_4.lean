module

public import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Akdeniz University Mathematical Olympiad 1999, High Schools 1 and 2, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1192224p5819855)

## Restatement

Start with $a_1=2$. Each subsequent term is the sum of the fifth powers
of the decimal digits of the preceding term. Thus $a_2=32$ and $a_3=275$.
Prove that two terms of this sequence are equal.

## Solution

If a number has at most six digits, the sum of their fifth powers is at most
$$
6\cdot9^5=354294<10^6.
$$
Since $a_1=2$, induction shows that every term has at most six digits.
Thus two terms must be equal by the pigeonhole principle. $\square$
-/

namespace Bariz.Turkey.Akdeniz1999.P1_2_4

@[expose] public def nextTerm (n : ℕ) := ((Nat.digits 10 n).map (· ^ 5)).sum

private lemma digit_bound (ds : List ℕ) (h : ∀ d ∈ ds, d < 10) :
    (ds.map (· ^ 5)).sum ≤ ds.length * 9 ^ 5 := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have le := Nat.pow_le_pow_left (show d ≤ 9 from Nat.le_of_lt_succ (h d (by simp))) 5
    have rest := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, add_comm]
    exact Nat.add_le_add rest le

private lemma six_digits {n : ℕ} (h : n < 10 ^ 6) : nextTerm n < 10 ^ 6 := by
  have len := (Nat.digits_length_le_iff (by decide : 1 < 10) n).mpr h
  have bound := digit_bound (Nat.digits 10 n) (fun _ hd => Nat.digits_lt_base (by decide) hd)
  exact lt_of_le_of_lt (bound.trans (Nat.mul_le_mul_right _ len)) (by decide)

public theorem solution (a : ℕ → ℕ) (first : a 1 = 2)
    (step : ∀ n, 1 ≤ n → a (n + 1) = nextTerm (a n)) :
    ∃ i j : ℕ, 1 ≤ i ∧ i < j ∧ a i = a j := by
  have small (n : ℕ) : a (n + 1) < 10 ^ 6 := by
    induction n with
    | zero => rw [Nat.zero_add, first]; decide
    | succ n ih => rw [step _ (by omega)]; exact six_digits ih
  let f (n : ℕ) : Fin (10 ^ 6) := ⟨a (n + 1), small n⟩
  obtain ⟨i, j, ne, eq⟩ := Finite.exists_ne_map_eq_of_infinite f
  have h : a (i + 1) = a (j + 1) := congrArg Fin.val eq
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact ⟨i + 1, j + 1, by omega, by omega, h⟩
  · exact ⟨j + 1, i + 1, by omega, by omega, h.symm⟩

end Bariz.Turkey.Akdeniz1999.P1_2_4
