module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Bounds.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.IntervalCases

/-!
# Turkey Junior Mathematical Olympiad 2000, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h517022p2908479)

## Restatement

Find the least positive integer $n$ such that
$$
15\mid a_1a_2\cdots a_{15}(a_1^n+\cdots+a_{15}^n)
$$
for all positive integers $a_1,\ldots,a_{15}$.

## Solution

The answer is $4$. For every integer $x$, Fermat's little theorem gives
$x^5\equiv x$ modulo both $3$ and $5$, hence modulo $15$. Writing
$A=a_1\cdots a_{15}$, we have $Aa_i^4\equiv A\pmod{15}$ because
$a_i$ is a factor of $A$. Adding the fifteen congruences gives the result.

To exclude $n=1,2,3$, take one entry equal to $2$ and all the others
equal to $1$. Then $2(14+2^n)$ is respectively $32,36,44$, none divisible
by $15$. $\square$
-/

namespace Bariz.Turkey.JMO2000.P2

open Finset

private lemma term (a : Fin 15 → ZMod 15) (i : Fin 15) :
    (∏ j, a j) * a i ^ 4 = ∏ j, a j := by
  have e : a i * a i ^ 4 = a i :=
    (by decide +kernel : ∀ x : ZMod 15, x * x ^ 4 = x) (a i)
  rw [← prod_erase_mul _ _ (mem_univ i), mul_assoc, e]

public theorem solution :
    IsLeast {n : ℕ | 0 < n ∧ ∀ a : Fin 15 → ℕ, (∀ i, 0 < a i) →
      15 ∣ (∏ i, a i) * ∑ i, a i ^ n} 4 := by
  constructor
  · refine ⟨by decide, fun a _ ↦ ?_⟩
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [mul_sum]
    simp_rw [term (fun i ↦ (a i : ZMod 15))]
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [ZMod.natCast_self, zero_mul]
  · rintro n ⟨hn, h⟩
    have e := h (fun i ↦ if i = 0 then 2 else 1) (by intro i; split <;> decide)
    by_contra! lt
    interval_cases n <;> revert e <;> decide +kernel

end Bariz.Turkey.JMO2000.P2
