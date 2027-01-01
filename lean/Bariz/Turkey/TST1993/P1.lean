module

public import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 1993, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h416872p2348788)

## Restatement

Show that there is an infinite arithmetic progression of positive integers
starting at $16$, with positive common difference, in which the number
of positive divisors of every term is divisible by $5$. Find the least
possible common difference.

## Solution

If the common difference is less than $32$, the second term lies between
$17$ and $47$. A number with divisor count divisible by $5$ must have a
prime exponent congruent to $4$ modulo $5$, by the divisor count formula.
In this range only $2$ could have such an exponent, and it would have to
be exactly $4$. There is no odd multiple of $16$ in this range.

Conversely, $16+32k=2^4(1+2k)$ has exactly $5$ times as many divisors
as $1+2k$. Thus the minimum common difference is $32$. $\square$
-/

namespace Bariz.Turkey.TST1993.P1

public def Works (d : ℕ) : Prop :=
  0 < d ∧ ∀ k : ℕ, 5 ∣ (16 + d * k).divisors.card

public theorem solution : IsLeast {d | Works d} 32 := by
  constructor
  · refine ⟨by decide, fun k ↦ ?_⟩
    have cop : Nat.Coprime 2 (1 + 2 * k) :=
      Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
    rw [show 16 + 32 * k = 2 ^ 4 * (1 + 2 * k) by ring, (cop.pow_left 4).card_divisors_mul]
    exact dvd_mul_of_dvd_left (by decide) _
  · intro d hd
    have h := hd.2 1
    rw [mul_one] at h
    by_contra! lt
    have small : ∀ i : Fin 32, 0 < i.val → ¬ 5 ∣ (16 + i.val).divisors.card := by
      decide +kernel
    exact small ⟨d, lt⟩ hd.1 h

end Bariz.Turkey.TST1993.P1
