module

public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

/-!
# Akdeniz University Mathematical Olympiad 2011, High Schools 2 and 3, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1191396p5812742)

## Restatement

Let $(a_n)$ be a nonconstant arithmetic progression of positive integers.
For $a_n>1$, let $p_n$ be its greatest prime factor.
Prove that the sequence $a_n/p_n$ is unbounded.

## Solution

We omit a possible initial term $1$, which has no prime factor. The note in
the archived question defines the desired property as unboundedness.

Write the progression as $a+nd$ for $n\ge0$, where $a,d$ are positive integers.
Given a positive integer $M$, choose a term $x>M$. Now
$$
x(1+Md)=x+Mxd
$$
is another term of the progression. Its greatest prime factor must divide $x$
or $1+Md$. After dividing by this prime we still have at least the other
factor, and both factors exceed $M$. $\square$
-/

namespace Bariz.Turkey.Akdeniz2011.P2_3_4

private lemma quotient {x y p M : ℕ} (hx : M < x) (hy : M < y)
    (hp : p.Prime) (d : p ∣ x * y) : M < x * y / p := by
  apply (Nat.le_div_iff_mul_le hp.pos).mpr
  rcases hp.dvd_mul.mp d with dx | dy
  · rw [mul_comm x y]
    exact Nat.mul_le_mul hy (Nat.le_of_dvd (by omega) dx)
  · exact Nat.mul_le_mul hx (Nat.le_of_dvd (by omega) dy)

public theorem solution (a d : ℕ) (ha : 0 < a) (hd : 0 < d) (M : ℕ) :
    ∃ n p : ℕ, 1 < a + n * d ∧ IsGreatest (↑(a + n * d).primeFactors) p ∧
      M < (a + n * d) / p := by
  let x := a + (M + 1) * d
  let y := 1 + M * d
  have hx : M + 1 < x := by
    have := Nat.le_mul_of_pos_right (M + 1) hd
    omega
  have hy : M < y := by
    have := Nat.le_mul_of_pos_right M hd
    omega
  have large : 1 < x * y :=
    lt_of_lt_of_le (by omega : 1 < x) (Nat.le_mul_of_pos_right _ (by omega))
  refine ⟨M + 1 + M * x, ?_⟩
  rw [show a + (M + 1 + M * x) * d = x * y by unfold x y; ring]
  have max := Finset.isGreatest_max' _ (Nat.nonempty_primeFactors.mpr large)
  obtain ⟨hp, dv, _⟩ := Nat.mem_primeFactors.mp max.1
  exact ⟨_, large, max, quotient (by omega : M < x) hy hp dv⟩

end Bariz.Turkey.Akdeniz2011.P2_3_4
