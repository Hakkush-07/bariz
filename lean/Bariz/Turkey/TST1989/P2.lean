module

public import Mathlib.Algebra.Group.Even
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 1989, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h553567p3215997)

## Restatement

A double number is a positive integer whose decimal representation
consists of two identical blocks of digits, each beginning with a
nonzero digit. For example, $360360$ is a double number, but $36036$
is not. Prove that infinitely many double numbers are perfect squares.

## Solution

Repeating a $k$-digit block $b$ gives $b(10^k+1)$. We want $b$ to be
a rational square times $10^k+1$, with exactly $k$ digits.

Since $10^7\equiv31\pmod{49}$ and $31^3\equiv-1\pmod{49}$, we have
$10^{21}\equiv-1\pmod{49}$. Hence for every $k=42t+21$ with $t\ge0$,
the number $u=(10^k+1)/49$ is an integer. Take $b=9u$. Then
$$
10^{k-1}<\frac9{49}(10^k+1)<10^k,
$$
so $b$ has exactly $k$ digits, and repeating it gives
$$
9u(10^k+1)=9u\cdot49u=(21u)^2.
$$
These squares have $2k$ digits, so they are all distinct. $\square$
-/

namespace Bariz.Turkey.TST1989.P2

@[expose] public def DoubleNumber (n : ℕ) : Prop :=
  ∃ d b : ℕ, 10 ^ d ≤ b ∧ b < 10 ^ (d + 1) ∧ n = b * (10 ^ (d + 1) + 1)

private lemma divisible (t : ℕ) : 49 ∣ 10 ^ (42 * t + 21) + 1 := by
  have h : 10 ^ 42 ≡ 1 [MOD 49] := by decide
  rw [pow_add, pow_mul, ← Nat.modEq_zero_iff_dvd]
  calc
    _ ≡ 1 ^ t * 10 ^ 21 + 1 [MOD 49] := ((h.pow t).mul_right _).add_right _
    _ ≡ 0 [MOD 49] := by rw [one_pow, one_mul]; decide

public theorem solution : {n : ℕ | DoubleNumber n ∧ IsSquare n}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro t
  let d := 42 * t + 20
  obtain ⟨u, hu⟩ : 49 ∣ 10 ^ (d + 1) + 1 := divisible t
  have bound : t < 10 ^ d := (show t ≤ d by unfold d; omega).trans_lt
    (Nat.lt_pow_self (by decide))
  have digits : 10 ^ d ≤ 9 * u ∧ 9 * u < 10 ^ (d + 1) := by
    rw [pow_succ 10 d] at hu ⊢
    omega
  refine ⟨9 * u * (10 ^ (d + 1) + 1), ⟨⟨d, 9 * u, digits.1, digits.2, rfl⟩,
    ⟨21 * u, ?_⟩⟩, ?_⟩
  · rw [hu]
    ring
  · exact (bound.trans_le digits.1).trans_le (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

end Bariz.Turkey.TST1989.P2
