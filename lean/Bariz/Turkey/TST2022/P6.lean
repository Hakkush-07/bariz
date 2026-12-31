module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2022, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2800676p24671053)

## Restatement

An integer polynomial $P$ excludes a prime $p$ if $p\nmid P(n)$ for every
integer $n$. Does there exist an integer polynomial of degree $5$ which
excludes exactly one prime and has no rational root?

## Solution

**Answer.** Yes. Take
$$
P(x)=(x^2+x+1)(2x^3+1).
$$
The first factor is positive for all real $x$. If $a/b$ in lowest terms
were a root of the second, we would have $2a^3=-b^3$. Then $b$ is even,
so $4\mid a^3$ and $a$ is even as well, a contradiction.

Both factors are odd at every integer. Now fix an odd prime $p$ and work
modulo $p$. If the map $x\mapsto x^3$ is injective, it is also surjective,
so some $x$ satisfies $x^3=-1/2$. Otherwise there are distinct $a,b$
with $a^3=b^3$. Then $b\ne0$ and
$$
0=(a-b)(a^2+ab+b^2),
$$
so $a/b$ is a root of the first factor. Thus $2$ is the only prime
excluded by $P$. $\square$
-/

namespace Bariz.Turkey.TST2022.P6

open Polynomial

@[expose] public def Excludes (P : ℤ[X]) (p : ℕ) : Prop :=
  ∀ n : ℤ, ¬ (p : ℤ) ∣ P.eval n

private noncomputable def examplePoly : ℤ[X] := (X ^ 2 + X + 1) * (C 2 * X ^ 3 + 1)

private lemma parity (a b : ℕ) (h : 2 * a ^ 3 = b ^ 3) : ¬a.Coprime b := by
  intro cop
  have even : 2 ∣ b := Nat.prime_two.dvd_of_dvd_pow ⟨_, h.symm⟩
  obtain ⟨k, hk⟩ := even
  have even' : 2 ∣ a := by
    apply Nat.prime_two.dvd_of_dvd_pow (n := 3)
    rw [hk, mul_pow] at h
    exact ⟨2 * k ^ 3, by omega⟩
  have both := Nat.dvd_gcd even' (show 2 ∣ b from ⟨k, hk⟩)
  rw [cop.gcd_eq_one] at both
  contradiction

private lemma no_root (x : ℚ) : examplePoly.eval₂ (Int.castRingHom ℚ) x ≠ 0 := by
  have pos : 0 < x ^ 2 + x + 1 := by nlinarith [sq_nonneg (2 * x + 1)]
  have cubic : 2 * x ^ 3 + 1 ≠ 0 := by
    intro h
    have den : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
    rw [← x.num_div_den] at h
    field_simp at h
    have e : (2 : ℤ) * x.num ^ 3 = -(x.den : ℤ) ^ 3 := by
      exact_mod_cast (by linarith : (2 : ℚ) * x.num ^ 3 = -(x.den : ℚ) ^ 3)
    have eq := congrArg Int.natAbs e
    simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_natCast] at eq
    exact parity _ _ eq x.reduced
  simpa [examplePoly] using mul_ne_zero pos.ne' cubic

private lemma root_mod {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    ∃ x : ZMod p, (x ^ 2 + x + 1) * (2 * x ^ 3 + 1) = 0 := by
  have two : (2 : ZMod p) ≠ 0 := by
    intro bad
    have d := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using bad)
    have ne := (Fact.out : p.Prime).ne_one
    exact hp ((Nat.dvd_prime Nat.prime_two).mp d |>.resolve_left ne)
  by_cases inj : Function.Injective (fun x : ZMod p => x ^ 3)
  · obtain ⟨x, hx⟩ := Finite.injective_iff_surjective.mp inj (-1 / 2)
    change x ^ 3 = -1 / 2 at hx
    refine ⟨x, mul_eq_zero.mpr (Or.inr ?_)⟩
    rw [hx, mul_div_cancel₀ _ two, neg_add_cancel]
  · unfold Function.Injective at inj
    push Not at inj
    obtain ⟨a, b, h, ne⟩ := inj
    have bz : b ≠ 0 := by
      rintro rfl
      rw [zero_pow (by decide : 3 ≠ 0)] at h
      exact ne (eq_zero_of_pow_eq_zero h)
    have f : (a - b) * (a ^ 2 + a * b + b ^ 2) = 0 := by
      rw [show (a - b) * (a ^ 2 + a * b + b ^ 2) = a ^ 3 - b ^ 3 by ring, h, sub_self]
    refine ⟨a / b, mul_eq_zero.mpr (Or.inl ?_)⟩
    field_simp
    rw [mul_zero, mul_add, ← pow_two]
    exact (mul_eq_zero.mp f).resolve_left (sub_ne_zero.mpr ne)

private lemma only_two {p : ℕ} (hp : p.Prime) : Excludes examplePoly p ↔ p = 2 := by
  constructor
  · intro excludes
    by_contra ne
    let _ : Fact p.Prime := ⟨hp⟩
    obtain ⟨x, hx⟩ := root_mod ne
    apply excludes x.val
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa [examplePoly] using hx
  · rintro rfl n d
    have eq := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr d
    have never : ∀ x : ZMod 2, (x ^ 2 + x + 1) * (2 * x ^ 3 + 1) ≠ 0 := by decide
    exact never n (by simpa [examplePoly] using eq)

public theorem solution :
    ∃ P : ℤ[X], P.natDegree = 5 ∧ (∀ x : ℚ, P.eval₂ (Int.castRingHom ℚ) x ≠ 0) ∧
      ∃! p : ℕ, p.Prime ∧ Excludes P p := by
  refine ⟨examplePoly, ?_, no_root,
    2, ⟨Nat.prime_two, (only_two Nat.prime_two).mpr rfl⟩, fun _ h => (only_two h.1).mp h.2⟩
  unfold examplePoly
  compute_degree!

end Bariz.Turkey.TST2022.P6
