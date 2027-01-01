module

public import Mathlib.Data.Nat.Basic

/-!
# Turkey Junior Mathematical Olympiad 2004, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h517348p2910503)

## Restatement

A positive integer $n$ is the sum of two positive divisors of $n+6$.
Find all possible values of $n$.

## Solution

Write $n=x+y$ with $x\le y$. Since $y\mid x+6$, we have $y\le x+6$.
Also $x\mid y-x+6$, so $x\le 12$.

Put $d=y-x$. For $0\le d<6$, the conditions become $x\mid 6+d$ and
$x+d\mid 6-d$. Checking the divisors gives $2,4,6,12$ for $d=0$,
$6$ for $d=2$, $12$ for $d=4$ and no values for odd $d$.
For $d=6$, any divisor $x$ of $12$ works, giving $8,10,12,14,18,30$.
The answer is therefore $\{2,4,6,8,10,12,14,18,30\}$. $\square$
-/

namespace Bariz.Turkey.JMO2004.P2

public def Works (n : ℕ) : Prop :=
  ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ x ∣ n + 6 ∧ y ∣ n + 6

private lemma sorted {x y : ℕ} (hx : 0 < x) (le : x ≤ y)
    (a : x ∣ x + y + 6) (b : y ∣ x + y + 6) :
    x + y ∈ [2, 4, 6, 8, 10, 12, 14, 18, 30] := by
  have h₁ : y ∣ x + 6 := by
    rw [show x + y + 6 = y + (x + 6) by omega] at b
    exact (Nat.dvd_add_right (Nat.dvd_refl y)).mp b
  have h₂ : x ∣ y - x + 6 := by
    rw [show x + y + 6 = x + x + (y - x + 6) by omega] at a
    exact (Nat.dvd_add_right (Nat.dvd_add (Nat.dvd_refl x) (Nat.dvd_refl x))).mp a
  have := Nat.le_of_dvd (by omega) h₁
  have := Nat.le_of_dvd (by omega) h₂
  have check : ∀ i : Fin 13, ∀ j : Fin 19,
      0 < i.val → i.val ≤ j.val → i.val ∣ i.val + j.val + 6 →
      j.val ∣ i.val + j.val + 6 → i.val + j.val ∈ [2, 4, 6, 8, 10, 12, 14, 18, 30] := by
    decide +kernel
  exact check ⟨x, by omega⟩ ⟨y, by omega⟩ hx le a b

public theorem solution (n : ℕ) :
    Works n ↔ n ∈ [2, 4, 6, 8, 10, 12, 14, 18, 30] := by
  constructor
  · rintro ⟨x, y, hx, hy, rfl, a, b⟩
    rcases le_total x y with h | h
    · exact sorted hx h a b
    · rw [Nat.add_comm x] at a b ⊢
      exact sorted hy h b a
  · intro h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, 1, by decide⟩
    · exact ⟨2, 2, by decide⟩
    · exact ⟨3, 3, by decide⟩
    · exact ⟨1, 7, by decide⟩
    · exact ⟨2, 8, by decide⟩
    · exact ⟨6, 6, by decide⟩
    · exact ⟨4, 10, by decide⟩
    · exact ⟨6, 12, by decide⟩
    · exact ⟨12, 18, by decide⟩

end Bariz.Turkey.JMO2004.P2
