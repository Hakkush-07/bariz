module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Algebra.Ring.Parity

/-!
# Turkey Junior Mathematical Olympiad 2002, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h517070p2908773)

## Restatement

Find all ordered pairs of positive integers $(m,n)$ such that
$2^n-1$ divides $2^m+1$.

## Solution

Write $m=qn+r$ with $0\le r<n$. Since $2^n\equiv1\pmod{2^n-1}$,
we must have $2^n-1\mid2^r+1$. For $n\ge3$ this is impossible since
$$
0<2^r+1\le2^{n-1}+1<2^n-1.
$$
Every $m$ works when $n=1$. When $n=2$, we need $3\mid 2^m+1$, which
holds precisely for odd $m$. $\square$
-/

namespace Bariz.Turkey.JMO2002.P3

private lemma reduce (m n : ℕ) : 2 ^ n - 1 ∣ 2 ^ m + 1 ↔ 2 ^ n - 1 ∣ 2 ^ (m % n) + 1 := by
  have e : 2 ^ n ≡ 1 [MOD 2 ^ n - 1] :=
    ((Nat.modEq_iff_dvd' (Nat.one_le_pow n 2 (by decide))).mpr (dvd_refl _)).symm
  have h : 2 ^ m ≡ 2 ^ (m % n) [MOD 2 ^ n - 1] := by
    calc
      2 ^ m = 2 ^ (m % n) * (2 ^ n) ^ (m / n) := by
        rw [← pow_mul, ← pow_add, Nat.mod_add_div]
      _ ≡ 2 ^ (m % n) * 1 ^ (m / n) [MOD 2 ^ n - 1] :=
        (e.pow _).mul_left _
      _ = _ := by rw [one_pow, mul_one]
  exact (h.add_right 1).dvd_iff (dvd_refl _)

public theorem solution {m n : ℕ} (_hm : 0 < m) (hn : 0 < n) :
    2 ^ n - 1 ∣ 2 ^ m + 1 ↔ n = 1 ∨ (n = 2 ∧ Odd m) := by
  rw [reduce]
  rcases (show n = 1 ∨ n = 2 ∨ 3 ≤ n by omega) with rfl | rfl | h
  · simp
  · rw [Nat.odd_iff]
    rcases (show m % 2 = 0 ∨ m % 2 = 1 by omega) with he | he <;> rw [he] <;> decide
  · have small := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show m % n ≤ n - 1 from Nat.le_pred_of_lt (Nat.mod_lt _ hn))
    have big := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ n - 1 by omega)
    have eq : 2 ^ n = 2 ^ (n - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel hn]
    constructor
    · intro d
      have := Nat.le_of_dvd (Nat.succ_pos _) d
      omega
    · intro bad
      omega

end Bariz.Turkey.JMO2002.P3
