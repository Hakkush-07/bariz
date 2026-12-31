module

public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

/-!
# Turkey JBMO Team Selection Test 2016, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1246256p6393813)

## Restatement

Let $n$ be a positive integer and $p,q$ be primes such that
$$
pq\mid n^p+2,\qquad n+2\mid n^p+q^p.
$$
Prove that $q\mid4^m n+2$ for some positive integer $m$.

## Solution

If $q=2$, take $m=1$. Otherwise, Fermat's little theorem gives
$n\equiv n^p\equiv-2\pmod p$. Thus $p\mid n+2$ and so
$$
0\equiv n^p+q^p\equiv -2+q\pmod p.
$$
Write $q=pt+2$. Since $q$ is odd, $t$ is odd. Also $q\nmid n$,
as $q\mid n^p+2$ and $q>2$. Taking $m=(t+1)/2$, we get
$$
4^m n=2\cdot2^t n\equiv2(-n^p)^t n
=-2n^{pt+1}=-2n^{q-1}\equiv-2\pmod q.
$$
This proves the claim. $\square$
-/

namespace Bariz.Turkey.JTST2016.P3

private lemma residue {n p q : ℕ} (hp : p.Prime) (h : p ∣ n ^ p + 2)
    (d : n + 2 ∣ n ^ p + q ^ p) : q ≡ 2 [MOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  have a := (ZMod.natCast_eq_zero_iff _ _).mpr h
  push_cast at a
  rw [ZMod.pow_card] at a
  have e : p ∣ n + 2 := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; exact a)
  have b := (ZMod.natCast_eq_zero_iff _ _).mpr (e.trans d)
  push_cast at b
  rw [ZMod.pow_card, ZMod.pow_card] at b
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  exact add_left_cancel (b.trans a.symm)

public theorem solution (n p q : ℕ) (_hn : 0 < n) (hp : p.Prime) (hq : q.Prime)
    (h : p * q ∣ n ^ p + 2) (d : n + 2 ∣ n ^ p + q ^ p) :
    ∃ m : ℕ, 0 < m ∧ q ∣ 4 ^ m * n + 2 := by
  by_cases two : q = 2
  · subst q
    exact ⟨1, one_pos, by omega⟩
  have e := residue hp ((dvd_mul_right p q).trans h) d
  have div : p ∣ q - 2 := Nat.modEq_iff_dvd' hq.two_le |>.mp e.symm
  obtain ⟨t, ht⟩ := div
  have eq : q = p * t + 2 := by have := hq.two_le; omega
  have odd : Odd t := by
    have hh := hq.odd_of_ne_two two
    rw [eq, Nat.odd_iff, Nat.add_mod, Nat.mul_mod] at hh
    rw [Nat.odd_iff]
    have : p % 2 = 0 ∨ p % 2 = 1 := by omega
    rcases this with he | he <;> simp [he] at hh
    omega
  have : Fact q.Prime := ⟨hq⟩
  have a := (ZMod.natCast_eq_zero_iff _ _).mpr ((dvd_mul_left q p).trans h)
  push_cast at a
  have ne : (n : ZMod q) ≠ 0 := by
    intro hn
    rw [hn, zero_pow hp.ne_zero, zero_add] at a
    have bad : q ∣ 2 := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; exact a)
    have := hq.two_le
    have := Nat.le_of_dvd (by decide) bad
    omega
  let m := (t + 1) / 2
  have len : 2 * m = t + 1 := by unfold m; rw [Nat.odd_iff] at odd; omega
  refine ⟨m, by omega, (ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
  push_cast
  have neg : (2 : ZMod q) = -((n : ZMod q) ^ p) := eq_neg_of_add_eq_zero_right a
  calc
    (4 : ZMod q) ^ m * n + 2 = 2 * (2 : ZMod q) ^ t * n + 2 := by
      rw [show (4 : ZMod q) = 2 ^ 2 by ring, ← pow_mul, len, pow_succ']
    _ = 2 * (-((n : ZMod q) ^ p)) ^ t * n + 2 := by rw [← neg]
    _ = -(2 : ZMod q) * (n : ZMod q) ^ (q - 1) + 2 := by
      rw [odd.neg_pow, ← pow_mul, show q - 1 = p * t + 1 by omega, pow_succ]
      ring
    _ = 0 := by rw [ZMod.pow_card_sub_one_eq_one ne]; ring

end Bariz.Turkey.JTST2016.P3
