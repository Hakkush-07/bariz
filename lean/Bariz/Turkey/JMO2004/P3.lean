module

public import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic.Linarith

/-!
# Turkey Junior Mathematical Olympiad 2004, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h517349p2910504)

## Restatement

On the same evening, more than $\frac13$ of the students at a school are
going to the cinema, more than $\frac3{10}$ to the theatre and more than
$\frac4{11}$ to a concert. No student is going to more than one event.
What is the smallest possible number of students at the school?

## Solution

Let $n$ be the number of students and $a,b,c$ the three group sizes.
Since the numbers are integers,
$$
3a\ge n+1,\qquad 10b\ge 3n+1,\qquad 11c\ge 4n+1.
$$
Multiplying by $110,33,30$, respectively, and adding gives
$$
330n\ge 330(a+b+c)\ge 329n+173.
$$
Hence $n\ge173$, and equality is attained for $(a,b,c)=(58,52,63)$.
$\square$
-/

namespace Bariz.Turkey.JMO2004.P3

public theorem solution : IsLeast {n : ℕ | ∃ a b c : ℕ,
    a + b + c ≤ n ∧ n < 3 * a ∧ 3 * n < 10 * b ∧ 4 * n < 11 * c} 173 := by
  refine ⟨⟨58, 52, 63, by decide⟩, ?_⟩
  rintro n ⟨a, b, c, h, ha, hb, hc⟩
  linarith [Nat.succ_le_of_lt ha, Nat.succ_le_of_lt hb, Nat.succ_le_of_lt hc]

end Bariz.Turkey.JMO2004.P3
