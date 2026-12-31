module

public import Mathlib.Data.Nat.Digits.Div

/-!
# Akdeniz University Mathematical Olympiad 1997, High School 1, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1191660p5815212)

## Restatement

Write $T(k)$ for the sum of the decimal digits of a natural number $k$.
If $T(n)=T(1997n)$, prove that $9\mid n$.

## Solution

Every power of $10$ is congruent to $1$ modulo $9$, so $T(k)\equiv k\pmod9$.
Consequently
$$
n\equiv T(n)=T(1997n)\equiv 1997n\equiv -n\pmod9.
$$
Thus $9\mid 2n$ and hence $9\mid n$. $\square$
-/

namespace Bariz.Turkey.Akdeniz1997.P1_3

@[expose] public def T (n : ℕ) := (Nat.digits 10 n).sum

public theorem solution (n : ℕ) (h : T n = T (1997 * n)) : 9 ∣ n := by
  have eq : n ≡ T n [MOD 9] := Nat.modEq_nine_digits_sum n
  rw [h] at eq
  have cong := eq.trans (Nat.modEq_nine_digits_sum (1997 * n)).symm
  unfold Nat.ModEq at cong
  omega

end Bariz.Turkey.Akdeniz1997.P1_3
