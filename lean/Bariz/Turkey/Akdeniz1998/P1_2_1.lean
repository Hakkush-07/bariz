module

public import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Akdeniz University Mathematical Olympiad 1998, High Schools 1 and 2, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1191685p5815337)

## Restatement

Prove that $k(k+1)(k+2)(k+3)$ is not a perfect square for any positive integer $k$.

## Solution

Put $t=k(k+3)$. Then
$$
k(k+1)(k+2)(k+3)=t(t+2)=(t+1)^2-1.
$$
Since $t>0$, this number lies strictly between $t^2$ and $(t+1)^2$. $\square$
-/

namespace Bariz.Turkey.Akdeniz1998.P1_2_1

public theorem solution (k : ℕ) (hk : 0 < k) :
    ¬ ∃ m : ℕ, k * (k + 1) * (k + 2) * (k + 3) = m ^ 2 := by
  rintro ⟨m, hm⟩
  let t := k * (k + 3)
  have ht : 0 < t := Nat.mul_pos hk (by omega)
  have e : m ^ 2 = t * (t + 2) := hm.symm.trans (by unfold t; ring)
  rcases le_or_gt m t with h | h
  · nlinarith [Nat.pow_le_pow_left h 2]
  · nlinarith [Nat.pow_le_pow_left (show t + 1 ≤ m by omega) 2]

end Bariz.Turkey.Akdeniz1998.P1_2_1
