module

public import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.FieldTheory.Finite.Basic

/-!
# Turkey Team Selection Test 1990, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h553558p3215972)

## Restatement

Let $k\ge2$ and let $n_1,\ldots,n_k$ be positive integers. Put
$n_{k+1}=n_1$. Suppose that
$$
n_{i+1}\mid 2^{n_i}-1\qquad(1\le i\le k).
$$
Prove that $n_1=\cdots=n_k=1$.

## Solution

Suppose some term exceeds $1$, and let $p$ be the smallest prime
dividing any term. Say $p\mid n_{i+1}$, with indices taken cyclically.
Then $2^{n_i}\equiv1\pmod p$, so $p$ is odd.

The order $d$ of $2$ modulo $p$ divides $n_i$, and by Fermat's little
theorem it also divides $p-1$. Since $2\not\equiv1\pmod p$, we have
$d>1$. A prime divisor $q$ of $d$ now divides $n_i$ and satisfies
$q\le p-1$, contradicting the choice of $p$. $\square$

## Formalization

The indices belong to $\mathrm{Fin}(k+2)$, so adding one wraps around
at the end of the cycle and its length can be any integer at least two.
-/

namespace Bariz.Turkey.TST1990.P6

private lemma smaller {m p : ℕ} (hm : 0 < m) (hp : p.Prime) (h : p ∣ 2 ^ m - 1) :
    ∃ q < p, q.Prime ∧ q ∣ m := by
  have : Fact p.Prime := ⟨hp⟩
  have congr : 1 ≡ 2 ^ m [MOD p] := (Nat.modEq_iff_dvd' (Nat.two_pow_pos m)).mpr h
  have e : (2 : ZMod p) ^ m = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr congr.symm
  have nz : (2 : ZMod p) ≠ 0 := by
    intro z
    rw [z, zero_pow hm.ne'] at e
    exact zero_ne_one e
  have ne : orderOf (2 : ZMod p) ≠ 1 := by
    rw [Ne, orderOf_eq_one_iff, ← one_add_one_eq_two]
    simp
  obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd ne
  have small := hd.trans (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz))
  have := hp.two_le
  exact ⟨q, (Nat.le_of_dvd (by omega) small).trans_lt (by omega), hq,
    hd.trans (orderOf_dvd_of_pow_eq_one e)⟩

public theorem solution {k : ℕ} (n : Fin (k + 2) → ℕ) (pos : ∀ i, 0 < n i)
    (step : ∀ i, n (i + 1) ∣ 2 ^ n i - 1) : ∀ i, n i = 1 := by
  have no_prime (p : ℕ) (hp : p.Prime) (i) : ¬p ∣ n i := by
    induction p using Nat.strong_induction_on generalizing i with
    | ind p ih =>
      intro h
      have prev := step (i - 1)
      rw [sub_add_cancel] at prev
      obtain ⟨q, lt, hq, hd⟩ := smaller (pos _) hp (h.trans prev)
      exact ih q lt hq _ hd
  intro i
  by_contra h
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd h
  exact no_prime p hp i hd

end Bariz.Turkey.TST1990.P6
