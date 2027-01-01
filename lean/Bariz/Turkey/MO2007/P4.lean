module

public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum.Prime

/-!
# Turkey Mathematical Olympiad 2007, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h433613p2450191)

## Restatement

Let $k>1$ be an integer such that $p=6k+1$ is prime. Put $m=2^p-1$.
Prove that
$$
\frac{2^{m-1}-1}{127m}
$$
is an integer.

## Solution

Fermat's little theorem gives $p\mid 2^p-2=m-1$. Since $2^6\equiv1\pmod7$,
we also have $7\mid 2(2^{6k}-1)=m-1$. Thus $2^{m-1}-1$ is divisible
by both $2^p-1$ and $2^7-1=127$.

As $127$ is prime and the order of $2$ modulo $127$ is $7$, it could
divide $2^p-1$ only if $7\mid p$. This is impossible since $p$ is a
prime greater than $7$. The two divisors are therefore coprime. $\square$
-/

namespace Bariz.Turkey.MO2007.P4

public theorem solution {k p m : ℕ} (hk : 1 < k) (eq : p = 6 * k + 1) (hp : p.Prime)
    (hm : m = 2 ^ p - 1) : 127 * m ∣ 2 ^ (m - 1) - 1 := by
  have cp : Nat.Coprime 127 m := by
    apply (show Nat.Prime 127 by norm_num).coprime_iff_not_dvd.mpr
    rw [hm, show 127 = 2 ^ 7 - 1 by decide,
      Nat.pow_sub_one_dvd_pow_sub_one_iff (by decide : 1 < 2)]
    intro h
    rcases hp.eq_one_or_self_of_dvd 7 h with ht | ht <;> omega
  have two : 2 ≤ 2 ^ p := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hp.pos
  have dp : p ∣ m - 1 := by
    have : Fact p.Prime := ⟨hp⟩
    have h : 2 ^ p ≡ 2 [MOD p] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by
      rw [Nat.cast_pow, ZMod.pow_card])
    rw [hm, Nat.sub_sub]
    exact (Nat.modEq_iff_dvd' two).mp h.symm
  have ds : 7 ∣ m - 1 := by
    have h : 2 ^ p ≡ 2 [MOD 7] := by
      rw [eq, pow_succ, pow_mul]
      simpa using ((show 2 ^ 6 ≡ 1 [MOD 7] by decide).pow k).mul_right 2
    rw [hm, Nat.sub_sub]
    exact (Nat.modEq_iff_dvd' two).mp h.symm
  apply cp.mul_dvd_of_dvd_of_dvd
  · exact (Nat.pow_sub_one_dvd_pow_sub_one_iff (by decide : 1 < 2)).mpr ds
  · rw [hm] at dp ⊢
    exact (Nat.pow_sub_one_dvd_pow_sub_one_iff (by decide : 1 < 2)).mpr dp

end Bariz.Turkey.MO2007.P4
