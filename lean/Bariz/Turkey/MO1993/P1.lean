module

public import Mathlib.Data.Nat.Basic
import Mathlib.FieldTheory.Finite.Basic

/-!
# Turkey Mathematical Olympiad 1993, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h116378p661107)

## Restatement

Prove that for some positive integer $n$, the decimal representation
of $1994\cdot1993^n$ ends in $1994$.

## Solution

Since $\gcd(1993,10000)=1$, Euler's theorem gives
$$1993^{\varphi(10000)}\equiv1\pmod{10000}.$$
Multiplying by $1994$ shows that $n=\varphi(10000)=4000$ works. $\square$
-/

namespace Bariz.Turkey.MO1993.P1

public theorem solution : ∃ n : ℕ, 0 < n ∧ (1994 * 1993 ^ n) % 10000 = 1994 := by
  obtain ⟨n, hn, h⟩ : ∃ n : ℕ, 0 < n ∧ 1993 ^ n ≡ 1 [MOD 10000] :=
    ⟨Nat.totient 10000, Nat.totient_pos.mpr (by decide), Nat.ModEq.pow_totient (by decide)⟩
  refine ⟨n, hn, ?_⟩
  have e := h.mul_left 1994
  rw [mul_one] at e
  exact e

end Bariz.Turkey.MO1993.P1
