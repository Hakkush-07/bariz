module

public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Turkey Team Selection Test 2001, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h528288p3004854)

## Restatement

Each of $2001$ children chooses a positive integer and writes it down
along with the names of some of the other children. Let $A_c$ be the sum
of the numbers of the children named by $c$, and $B_c$ the sum of the
numbers of the children who named $c$. Is it possible that $A_c-B_c>0$
for every child $c$?

## Solution

No. Let $x_c$ be the number of child $c$. Multiply each inequality by
$x_c$ and add them all. Whenever $c$ names $d$, we count $x_cx_d$
once on each side. Thus
$$
\sum_c x_c A_c=\sum_c x_c B_c,
$$
a contradiction. $\square$
-/

namespace Bariz.Turkey.TST2001.P1

open Finset

variable {ι : Type} [Fintype ι]

public def total (x : ι → ℕ) (names : ι → ι → Bool) (c : ι) :=
  ∑ d, if names c d then x d else 0

public theorem balance (x : ι → ℕ) (names : ι → ι → Bool) :
    ∑ c, x c * total x names c = ∑ c, x c * total x (flip names) c := by
  simp only [total, mul_sum, flip]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    by_cases e : names j i <;> simp [e, mul_comm]

public theorem solution (x : Fin 2001 → ℕ) (pos : ∀ c, 0 < x c)
    (names : Fin 2001 → Fin 2001 → Bool) :
    ¬ ∀ c, total x (flip names) c < total x names c := by
  intro h
  exact (sum_lt_sum_of_nonempty univ_nonempty
    (fun c _ => Nat.mul_lt_mul_of_pos_left (h c) (pos c))).ne (balance x names).symm

end Bariz.Turkey.TST2001.P1
