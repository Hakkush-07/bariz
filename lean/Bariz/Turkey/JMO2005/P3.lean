module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Int.Defs

/-!
# Turkey Junior Mathematical Olympiad 2005, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h517352p2910509)

## Restatement

Is there a sequence of $20$ integers whose sum is negative but in which the
sum of every three consecutive terms is positive?

## Solution

Yes. Repeat the block $(-4,-4,9)$ six times and append $-4,-4$.
Every three consecutive terms have sum $1$, whereas the sum of all
twenty terms is $6-8=-2$. $\square$
-/

namespace Bariz.Turkey.JMO2005.P3

open Finset

public theorem solution : ∃ a : ℕ → ℤ, (∑ i ∈ range 20, a i) < 0 ∧
    ∀ i < 18, 0 < a i + a (i + 1) + a (i + 2) := by
  refine ⟨fun i => if i % 3 = 2 then 9 else -4, by decide, ?_⟩
  intro i _
  simp only
  split_ifs <;> omega

end Bariz.Turkey.JMO2005.P3
