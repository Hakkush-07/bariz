module

public import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Akdeniz University Mathematical Olympiad 1999, High Schools 1 and 2, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1192217p5819776)

## Restatement

Show that there are no positive integers $m,n$ such that
$$
m^2+(m+1)^2=n^4+(n+1)^4.
$$

## Solution

Here $m,n$ are understood to be integers. Over the positive reals, for
instance, $n=1$ and $m=(\sqrt{33}-1)/2$ would work.

Put $t=n(n+1)$. Expanding the equation gives $m(m+1)=t(t+2)$.
But
$$
t(t+1)<t(t+2)<(t+1)(t+2),
$$
so the right side cannot be the product of two consecutive positive integers.
$\square$
-/

namespace Bariz.Turkey.Akdeniz1999.P1_2_2

public theorem solution (m n : ℕ) (hn : 0 < n) :
    m ^ 2 + (m + 1) ^ 2 ≠ n ^ 4 + (n + 1) ^ 4 := by
  intro eq
  let t := n * (n + 1)
  have ht : 0 < t := Nat.mul_pos hn (by omega)
  have e : m * (m + 1) = t * (t + 2) := by
    unfold t
    linarith
  rcases le_or_gt m t with h | h
  · nlinarith [Nat.mul_le_mul h (Nat.succ_le_succ h)]
  · have le : t + 1 ≤ m := h
    nlinarith [Nat.mul_le_mul le (Nat.succ_le_succ le)]

end Bariz.Turkey.Akdeniz1999.P1_2_2
