module

public import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Turkey JBMO Team Selection Test 2022, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2802471p24692969)

## Restatement

Let $a,b$ be distinct positive integers. If
$\frac{a^2+b^2}{(a-b)^2}$ is an integer, prove that
$\frac{a^3+b^3}{(a-b)^3}$ is also an integer.

## Solution

Write $a^2+b^2=q(a-b)^2$. Then
$$
(a+b)^2=2(a^2+b^2)-(a-b)^2=(2q-1)(a-b)^2.
$$
Hence $a-b\mid a+b$. The quotient is odd since its square is $2q-1$.
Writing $a+b=(2k+1)(a-b)$, we get $a=(k+1)(a-b)$ and $b=k(a-b)$.
Thus the second fraction equals $(k+1)^3+k^3$. In fact the same argument
works for any positive integer exponent. $\square$
-/

namespace Bariz.Turkey.JTST2022.P1

/-- The divisibility argument does not require positivity. -/
public theorem all_powers {a b : ℤ} (ne : a ≠ b)
    (h : (a - b) ^ 2 ∣ a ^ 2 + b ^ 2) (n : ℕ) :
    (a - b) ^ n ∣ a ^ n + b ^ n := by
  obtain ⟨q, eq⟩ := h
  have sq : (a + b) ^ 2 = (a - b) ^ 2 * (2 * q - 1) := by
    calc
      _ = 2 * (a ^ 2 + b ^ 2) - (a - b) ^ 2 := by ring
      _ = _ := by rw [eq]; ring
  have d : a - b ∣ a + b := (Int.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp ⟨_, sq⟩
  obtain ⟨t, ht⟩ := d
  rw [ht, mul_pow] at sq
  have odd := mul_left_cancel₀ (pow_ne_zero 2 (sub_ne_zero.mpr ne)) sq
  have rem : t % 2 = 1 := by
    by_contra bad
    have even : t % 2 = 0 := by omega
    have test : t ^ 2 % 2 = 0 := by rw [pow_two, Int.mul_emod, even]; simp
    omega
  let k := t / 2
  have form : t = 2 * k + 1 := by unfold k; omega
  rw [form] at ht
  have ha : a = (a - b) * (k + 1) := by linarith
  have hb : b = (a - b) * k := by linarith
  refine ⟨(k + 1) ^ n + k ^ n, ?_⟩
  rw [mul_add, ← mul_pow, ← mul_pow, ← ha, ← hb]

public theorem solution {a b : ℤ} (_ha : 0 < a) (_hb : 0 < b) (ne : a ≠ b)
    (h : (a - b) ^ 2 ∣ a ^ 2 + b ^ 2) : (a - b) ^ 3 ∣ a ^ 3 + b ^ 3 :=
  all_powers ne h 3

end Bariz.Turkey.JTST2022.P1
