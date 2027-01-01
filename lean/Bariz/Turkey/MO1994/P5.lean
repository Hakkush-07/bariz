module

public import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Linarith

/-!
# Turkey Mathematical Olympiad 1994, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h112312p638054)

## Restatement

Find all pairs $(s,t)$ of positive integers satisfying
$$t^2+1=s(s+1).$$

## Solution

Since $s\ge1$,
$$s^2\le t^2=s^2+s-1<(s+1)^2.$$
Thus $t=s$, so $s=1$. The only pair is $(1,1)$, which indeed works. $\square$
-/

namespace Bariz.Turkey.MO1994.P5

public theorem solution {s t : ℕ} (hs : 0 < s) (_ht : 0 < t) :
    t ^ 2 + 1 = s * (s + 1) ↔ s = 1 ∧ t = 1 := by
  constructor
  · intro h
    have le : s ≤ t := Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0) |>.mp (by linarith)
    have lt : t < s + 1 := Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0) |>.mp (by linarith)
    have e : t = s := by omega
    subst t
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩
    decide

end Bariz.Turkey.MO1994.P5
