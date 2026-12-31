module

public import Mathlib.Data.Nat.ModEq
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2021, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2567073p22012646)

## Restatement

Let $n$ be a positive integer. Prove that
$$
\frac{20\cdot5^n-2}{3^n+47}
$$
is not an integer.

## Solution

Suppose otherwise. If $n$ is even, then $4$ divides the denominator
and does not divide the numerator. If $n\equiv1\pmod4$, the same is
true for $5$. Thus $n\equiv3\pmod4$.

It follows that $3^n+47\equiv10\pmod{16}$. Put $m=(3^n+47)/2$, so
$m\equiv5\pmod8$. Since
$$
m\mid20\cdot5^n-2=\left(2\cdot5^{(n+1)/2}\right)^2-2,
$$
the number $2$ is a square modulo $m$. But the supplementary law
of quadratic reciprocity gives
$$
\left(\frac2m\right)=(-1)^{(m^2-1)/8}=-1
$$
for the Jacobi symbol, a contradiction. $\square$
-/

namespace Bariz.Turkey.TST2021.P1

private lemma residue (n : ℕ) :
    3 ^ n + 47 ≡ 3 ^ (n % 4) + 47 [MOD 80] := by
  have periodic : 3 ^ 4 ≡ 1 [MOD 80] := by decide
  have h := ((periodic.pow (n / 4)).mul_left (3 ^ (n % 4))).add_right 47
  rwa [← pow_mul, ← pow_add, Nat.mod_add_div, one_pow, mul_one] at h

/-- A square cannot be congruent to 2 modulo a number of the form 8t+5. -/
private lemma obstruction {m x : ℕ} (hm : m % 8 = 5) (hx : 2 ≤ x ^ 2)
    (div : m ∣ x ^ 2 - 2) : False := by
  have odd : m % 2 = 1 := by omega
  have symbol : jacobiSym 2 m = -1 := by
    rw [jacobiSym.at_two (Nat.odd_iff.mpr odd), ZMod.χ₈_nat_eq_if_mod_eight, hm, odd]
    decide
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one symbol
  refine ⟨(x : ZMod m), ?_⟩
  have zero := (ZMod.natCast_eq_zero_iff _ m).mpr div
  rw [Nat.cast_sub hx, sub_eq_zero] at zero
  rw [← sq]
  exact_mod_cast zero.symm

public theorem solution {n : ℕ} (_hn : 0 < n) : ¬3 ^ n + 47 ∣ 20 * 5 ^ n - 2 := by
  intro div
  have size : 0 < 5 ^ n := Nat.pow_pos (by decide)
  have eq := residue n
  rcases (show n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 by omega)
    with e | e | e | e <;> rw [e] at eq
  · have := ((eq.dvd_iff (by decide : 4 ∣ 80)).mpr (by decide)).trans div
    omega
  · have := ((eq.dvd_iff (by decide : 5 ∣ 80)).mpr (by decide)).trans div
    omega
  · have := ((eq.dvd_iff (by decide : 4 ∣ 80)).mpr (by decide)).trans div
    omega
  · have rem : (3 ^ n + 47) % 16 = 10 :=
      (eq.of_dvd (by decide : 16 ∣ 80)).trans (by decide : 3 ^ 3 + 47 ≡ 10 [MOD 16])
    have square : 20 * 5 ^ n = (2 * 5 ^ ((n + 1) / 2)) ^ 2 := by
      rw [mul_pow, ← pow_mul, show (n + 1) / 2 * 2 = n + 1 by omega, pow_succ]
      ring
    apply obstruction (m := (3 ^ n + 47) / 2) (x := 2 * 5 ^ ((n + 1) / 2)) (by omega)
    · rw [← square]
      omega
    · rw [← square]
      exact dvd_trans ⟨2, by omega⟩ div

end Bariz.Turkey.TST2021.P1
