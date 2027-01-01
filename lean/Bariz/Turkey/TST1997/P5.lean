module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 1997, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h448860p2526260)

## Restatement

Prove that for every prime $p\ge7$ there are a positive integer $n$ and
integers $x_i,y_i$ for $1\le i\le n$, none divisible by $p$, such that
$$
x_i^2+y_i^2\equiv x_{i+1}^2\pmod p
\qquad(1\le i\le n),\qquad x_{n+1}=x_1.
$$

## Solution

Use the Pythagorean triple $(3,4,5)$. In $\mathbb F_p$ put $t=5/3$ and
take $x_i,y_i$ to be the least nonnegative representatives of
$3t^{i-1},4t^{i-1}$. Both are nonzero since $p\ge7$. We have
$$
x_i^2+y_i^2\equiv (5t^{i-1})^2=(3t^i)^2\equiv x_{i+1}^2\pmod p.
$$
By Fermat's little theorem $t^{p-1}=1$, so $n=p-1$ closes the cycle.
$\square$

## Formalization

The indices start at zero, so the closing condition is $x_n=x_0$.
-/

namespace Bariz.Turkey.TST1997.P5

public theorem solution {p : ℕ} (hp : p.Prime) (h : 7 ≤ p) :
    ∃ n : ℕ, 0 < n ∧ ∃ x y : ℕ → ℤ, x n = x 0 ∧ ∀ i < n,
      ¬(p : ℤ) ∣ x i ∧ ¬(p : ℤ) ∣ y i ∧
        x i ^ 2 + y i ^ 2 ≡ x (i + 1) ^ 2 [ZMOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  have small (m : ℕ) (hm : 0 < m) (lt : m < p) : (m : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun hd ↦ lt.not_ge (Nat.le_of_dvd hm hd)
  have h₃ : (3 : ZMod p) ≠ 0 := by exact_mod_cast small 3 (by decide) (by omega)
  have h₄ : (4 : ZMod p) ≠ 0 := by exact_mod_cast small 4 (by decide) (by omega)
  have h₅ : (5 : ZMod p) ≠ 0 := by exact_mod_cast small 5 (by decide) (by omega)
  let t : ZMod p := 5 / 3
  have ht : t ≠ 0 := div_ne_zero h₅ h₃
  have eq : 3 * t = 5 := mul_div_cancel₀ _ h₃
  refine ⟨p - 1, by omega, fun i ↦ (3 * t ^ i).val, fun i ↦ (4 * t ^ i).val, ?_, ?_⟩
  · simp [ZMod.pow_card_sub_one_eq_one ht]
  · intro i _
    simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_eq_intCast_iff,
      Int.cast_natCast, Int.cast_add, Int.cast_pow, ZMod.natCast_zmod_val]
    refine ⟨mul_ne_zero h₃ (pow_ne_zero _ ht), mul_ne_zero h₄ (pow_ne_zero _ ht), ?_⟩
    rw [pow_succ' t i, ← mul_assoc, eq]
    ring

end Bariz.Turkey.TST1997.P5
