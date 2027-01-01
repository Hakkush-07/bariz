module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Algebra.BigOperators.Associated

/-!
# Turkey Team Selection Test 1999, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h486987p2728772)

## Restatement

Let $m\le n$ be positive integers and $p$ a prime. Write $m\prec_p n$
if every digit of $m$ in base $p$ is at most the corresponding digit of
$n$, padding with leading zeros. Prove that
$$
p\nmid\binom nm\quad\Longleftrightarrow\quad m\prec_p n.
$$

## Solution

Let $a_i,b_i$ be the digits of $m,n$ respectively, starting at the units
place. Modulo $p$ the binomial theorem gives
$$
(1+X)^n\equiv\prod_i (1+X^{p^i})^{b_i}.
$$
By uniqueness of base-$p$ expansions the coefficient of $X^m$ on the right
is $\prod_i\binom{b_i}{a_i}$, giving Lucas's congruence. A factor is zero
if $a_i>b_i$. Otherwise it divides $b_i!$ and hence is prime to $p$.
The product is therefore nonzero modulo $p$ exactly as claimed. $\square$
-/

namespace Bariz.Turkey.TST1999.P1

open Finset

private lemma digit {p a b : ℕ} (hp : p.Prime) (h : b < p) :
    ¬p ∣ b.choose a ↔ a ≤ b := by
  constructor
  · contrapose!
    intro hab
    rw [Nat.choose_eq_zero_of_lt hab]
    exact dvd_zero _
  · intro hab hd
    apply h.not_ge
    rw [← hp.dvd_factorial, ← Nat.choose_mul_factorial_mul_factorial hab]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _

public theorem solution {p m n : ℕ} (hp : p.Prime) (hmn : m ≤ n) :
    ¬p ∣ n.choose m ↔ ∀ i : ℕ, m / p ^ i % p ≤ n / p ^ i % p := by
  have : Fact p.Prime := ⟨hp⟩
  have hn : n < p ^ n := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp.two_le n)
  rw [(Choose.lucas_theorem_nat hn (hmn.trans_lt hn)).dvd_iff (dvd_refl _),
    hp.prime.dvd_finsetProd_iff]
  constructor
  · intro h i
    by_cases hi : i < n
    · exact (digit hp (Nat.mod_lt _ hp.pos)).mp fun hd ↦ h ⟨i, mem_range.mpr hi, hd⟩
    · have lt := (hmn.trans_lt hn).trans_le (Nat.pow_le_pow_right hp.pos (not_lt.mp hi))
      simp [Nat.div_eq_of_lt lt]
  · rintro h ⟨i, _, hd⟩
    exact (digit hp (Nat.mod_lt _ hp.pos)).mpr (h i) hd

end Bariz.Turkey.TST1999.P1
