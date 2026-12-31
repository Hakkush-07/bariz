module

public import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.Ring

/-!
# Turkey EGMO Team Selection Test 2016, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1248658p6420003)

## Restatement

Prove that for every squarefree integer $n>1$ there exist a prime $p$
and an integer $m$ such that
$$
p\mid n\qquad\text{and}\qquad n\mid p^2+pm^p.
$$

## Solution

Let $p$ be the largest prime divisor of $n$. As $p$ is coprime to
$(p-1)!$, there is a positive integer $e$ such that
$$
pe\equiv1\pmod{(p-1)!}.
$$
Take $m=(n-p)^e$. For every prime divisor $q$ of $n$ other than $p$,
we have $q-1\mid(p-1)!$, so $pe\equiv1\pmod{q-1}$. Hence by Fermat's
little theorem,
$$
m^p\equiv(-p)^{ep}\equiv-p\pmod q.
$$
Thus every prime divisor of $n$ divides $p(p+m^p)$. Since $n$ is
squarefree, the result follows. $\square$
-/

namespace Bariz.Turkey.GTST2016.P6

private lemma exponent {p : ℕ} (hp : p.Prime) :
    ∃ e : ℕ, 0 < e ∧ e * p ≡ 1 [MOD (p - 1).factorial] := by
  let d := (p - 1).factorial
  have cop : Nat.Coprime p d :=
    hp.coprime_iff_not_dvd.mpr fun h => by
      have := hp.dvd_factorial.mp h
      have := hp.two_le
      omega
  have pos := Nat.totient_pos.mpr (show 0 < d from Nat.factorial_pos _)
  refine ⟨p ^ (d.totient - 1), pow_pos hp.pos _, ?_⟩
  rw [← pow_succ, Nat.sub_add_cancel pos]
  exact Nat.ModEq.pow_totient cop

private lemma smaller {p q n e : ℕ} (hp : p.Prime) (hq : q.Prime) (hd : q ∣ n)
    (pn : p ≤ n) (lt : q < p) (he : 0 < e) (inv : e * p ≡ 1 [MOD (p - 1).factorial]) :
    q ∣ p + ((n - p) ^ e) ^ p := by
  have : Fact q.Prime := ⟨hq⟩
  have hmod := inv.of_dvd (Nat.dvd_factorial
    (by have := hq.two_le; omega : 0 < q - 1) (by omega))
  have one : 1 ≤ e * p := Nat.mul_pos he hp.pos
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' one).mp hmod.symm
  have eq : e * p = (q - 1) * k + 1 := by omega
  have nz : (p : ZMod q) ≠ 0 := by
    intro h
    have d := (ZMod.natCast_eq_zero_iff _ _).mp h
    exact (Nat.dvd_prime hp).mp d |>.elim hq.ne_one lt.ne
  have zero := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [← pow_mul, eq]
  push_cast [Nat.cast_sub pn]
  rw [zero, zero_sub, pow_succ, pow_mul, ZMod.pow_card_sub_one_eq_one (neg_ne_zero.mpr nz)]
  simp

public theorem solution (n : ℕ) (hn : 1 < n) (hs : Squarefree n) :
    ∃ (p : ℕ) (m : ℤ), p.Prime ∧ p ∣ n ∧ (n : ℤ) ∣ (p : ℤ) ^ 2 + p * m ^ p := by
  obtain ⟨r, hr, rd⟩ := Nat.exists_prime_and_dvd hn.ne'
  have ne : n.primeFactors.Nonempty :=
    ⟨r, Nat.mem_primeFactors.mpr ⟨hr, rd, by omega⟩⟩
  let p := n.primeFactors.max' ne
  obtain ⟨hp, pd, _⟩ := Nat.mem_primeFactors.mp (n.primeFactors.max'_mem ne)
  obtain ⟨e, he, inv⟩ := exponent hp
  let m := (n - p) ^ e
  have pos : p.Prime := hp
  have nonzero : p ^ 2 + p * m ^ p ≠ 0 :=
    (Nat.add_pos_left (pow_pos pos.pos _) _).ne'
  have result : n ∣ p ^ 2 + p * m ^ p := by
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hs]
    apply (Nat.prod_primeFactors_dvd_iff nonzero).mpr
    intro q hq
    obtain ⟨qprime, qd, _⟩ := Nat.mem_primeFactors.mp hq
    refine Nat.mem_primeFactors.mpr ⟨qprime, ?_, nonzero⟩
    rw [sq, ← mul_add]
    rcases (show q ≤ p from n.primeFactors.le_max' q hq).eq_or_lt with eq | lt
    · exact dvd_mul_of_dvd_left (dvd_of_eq eq) _
    exact dvd_mul_of_dvd_right
      (smaller pos qprime qd (Nat.le_of_dvd (by omega) pd) lt he inv) _
  exact ⟨p, m, pos, pd, by exact_mod_cast result⟩

end Bariz.Turkey.GTST2016.P6
