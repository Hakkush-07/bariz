module

public import Mathlib.Data.Int.Init
import Mathlib.Data.ZMod.Basic

/-!
# Turkey JBMO Team Selection Test 2026, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3822398p37946481)

## Restatement

Find all pairs of nonnegative integers $(a,b)$ for which $6^a-7^b$ is a
perfect square.

## Solution

**Answer.** $(a,b)=(0,0)$.

If $a>0$, then $6^a-7^b\equiv -1\pmod 3$, impossible for a square.
Thus $a=0$, and $1-7^b\ge 0$ forces $b=0$. This gives the square $0$. $\square$
-/

namespace Bariz.Turkey.JTST2026.P1

public theorem solution (a b : ℕ) :
    (∃ z : ℤ, 6 ^ a - 7 ^ b = z ^ 2) ↔ a = 0 ∧ b = 0 := by
  constructor
  · rintro ⟨z, eq⟩
    have ha : a = 0 := by
      by_contra ne
      have h := congrArg (fun x : ℤ => (x : ZMod 3)) eq
      push_cast at h
      rw [show (6 : ZMod 3) = 0 by decide, show (7 : ZMod 3) = 1 by decide,
        zero_pow ne, one_pow] at h
      exact (by decide : ∀ t : ZMod 3, 0 - 1 ≠ t ^ 2) _ h
    refine ⟨ha, ?_⟩
    rw [ha, pow_zero] at eq
    by_contra ne
    have gt := one_lt_pow₀ (by decide : (1 : ℤ) < 7) ne
    have := sq_nonneg z
    omega
  · rintro ⟨rfl, rfl⟩
    exact ⟨0, by decide⟩

end Bariz.Turkey.JTST2026.P1
