module

public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Akdeniz University Mathematical Olympiad 2011, High Schools 2 and 3, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1190549p5804891)

## Restatement

Let $m,n$ be positive integers and let $p\equiv2\pmod3$ be prime.
Prove that if $p\mid(m+n)^2-mn$, then $p\mid m$ and $p\mid n$.

## Solution

Since $(m+n)^2-mn=m^2+mn+n^2$, we have $m^3\equiv n^3\pmod p$.
Now $3\mid2p-1$, so raising both sides to the power $(2p-1)/3$ gives
$$
m\equiv m^{2p-1}\equiv n^{2p-1}\equiv n\pmod p
$$
by Fermat's little theorem. Hence $3n^2\equiv0\pmod p$. As $p\ne3$,
we obtain $p\mid n$ and therefore $p\mid m$. $\square$
-/

namespace Bariz.Turkey.Akdeniz2011.P2_3_1

variable {p : ℕ} [Fact p.Prime]

private lemma recover (h : p % 3 = 2) (x : ZMod p) :
    (x ^ 3) ^ (2 * (p / 3) + 1) = x := by
  rw [← pow_mul, show 3 * (2 * (p / 3) + 1) = p + (p - 1) by omega,
    pow_add, ZMod.pow_card, ← pow_succ', Nat.sub_add_cancel (by omega), ZMod.pow_card]

private lemma zero_pair (h : p % 3 = 2) (x y : ZMod p)
    (eq : x ^ 2 + x * y + y ^ 2 = 0) : x = 0 ∧ y = 0 := by
  have cube : x ^ 3 = y ^ 3 := by linear_combination (x - y) * eq
  have same : x = y := by rw [← recover h x, cube, recover h]
  subst x
  have three : (3 : ZMod p) ≠ 0 := by
    have hp : p.Prime := Fact.out
    have nd : ¬ p ∣ 3 := by
      intro hd
      rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd with e | e
      · exact hp.ne_one e
      · omega
    exact_mod_cast mt (ZMod.natCast_eq_zero_iff 3 p).mp nd
  have prod : (3 : ZMod p) * y ^ 2 = 0 := by linear_combination eq
  have square := (mul_eq_zero.mp prod).resolve_left three
  have zero : y = 0 := by simpa using square
  exact ⟨zero, zero⟩

public theorem solution (m n p : ℕ) (hp : p.Prime) (h : p % 3 = 2)
    (d : p ∣ (m + n) ^ 2 - m * n) : p ∣ m ∧ p ∣ n := by
  let : Fact p.Prime := ⟨hp⟩
  rw [show (m + n) ^ 2 = m ^ 2 + m * n + n ^ 2 + m * n by ring, Nat.add_sub_cancel] at d
  have eq := (ZMod.natCast_eq_zero_iff _ p).mpr d
  push_cast at eq
  rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff]
  exact zero_pair h m n eq

end Bariz.Turkey.Akdeniz2011.P2_3_1
