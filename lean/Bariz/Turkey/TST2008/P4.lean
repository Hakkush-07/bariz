module

public import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Turkey Team Selection Test 2008, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h197669p1087184)

## Restatement

Let $x_1=a$, $x_2=b$ and $x_{n+2}=2008x_{n+1}-x_n$ for $n\ge1$.
Prove that there are positive integers $a,b$ such that $1+2006x_{n+1}x_n$
is a perfect square for every $n\ge1$.

## Solution

Take $a=1$, $b=2008$. More generally, for the recurrence with coefficient
$m$ and initial values $1,m$, the expression
$$
x_n^2+x_{n+1}^2-mx_nx_{n+1}
$$
is invariant. Indeed, replacing $(u,v)$ by $(v,mv-u)$ leaves
$u^2+v^2-muv$ unchanged. Its initial value is $1$, so
$$
1+(m-2)x_nx_{n+1}=(x_{n+1}-x_n)^2.
$$
Taking $m=2008$ proves the result. $\square$
-/

namespace Bariz.Turkey.TST2008.P4

@[expose] public def term (m a b : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => a
  | 2 => b
  | n + 3 => m * term m a b (n + 2) - term m a b (n + 1)

private def invariant (m x y : ℤ) := x ^ 2 + y ^ 2 - m * x * y

public theorem identity (m : ℤ) (n : ℕ) :
    1 + (m - 2) * term m 1 m (n + 2) * term m 1 m (n + 1) =
      (term m 1 m (n + 2) - term m 1 m (n + 1)) ^ 2 := by
  have step (x y : ℤ) : invariant m y (m * y - x) = invariant m x y := by
    unfold invariant
    ring
  have h : invariant m (term m 1 m (n + 1)) (term m 1 m (n + 2)) = 1 := by
    induction n with
    | zero => change invariant m 1 m = 1; unfold invariant; ring
    | succ n ih => exact (step _ _).trans ih
  calc
    _ = invariant m (term m 1 m (n + 1)) (term m 1 m (n + 2)) +
        (m - 2) * term m 1 m (n + 2) * term m 1 m (n + 1) := by rw [h]
    _ = _ := by unfold invariant; ring

public theorem solution :
    ∃ a b : ℤ, 0 < a ∧ 0 < b ∧ ∀ n : ℕ, 1 ≤ n →
      ∃ t : ℤ, 1 + 2006 * term 2008 a b (n + 1) * term 2008 a b n = t ^ 2 := by
  refine ⟨1, 2008, by decide, by decide, ?_⟩
  rintro (_ | n) hn
  · omega
  · exact ⟨_, identity 2008 n⟩

end Bariz.Turkey.TST2008.P4
