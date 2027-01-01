module

public import Mathlib.Data.Int.GCD
public import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2002, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h528431p3006271)

## Restatement

Let $a,b$ be distinct integers such that $a^2+ab+b^2$ divides $ab(a+b)$.
Prove that $|a-b|>\sqrt[3]{ab}$.

## Solution

Put $D=a^2+ab+b^2$. Since $aD-ab(a+b)=a^3$ and similarly for $b$,
we have
$$
D\mid\gcd(a^3,b^3)=\gcd(a,b)^3\mid(a-b)^3.
$$
The last cube is nonzero, hence
$$
|a-b|^3\ge D=ab+a^2+b^2>ab.
$$
$\square$
-/

namespace Bariz.Turkey.TST2002.P1

private lemma common_cube (a b d : ℕ) (ha : d ∣ a ^ 3) (hb : d ∣ b ^ 3) :
    d ∣ a.gcd b ^ 3 := by
  by_cases za : a = 0
  · simpa [za] using hb
  by_cases zb : b = 0
  · simpa [zb] using ha
  have zd := ne_zero_of_dvd_ne_zero (pow_ne_zero 3 za) ha
  have zg : a.gcd b ≠ 0 := Nat.gcd_ne_zero_left za
  rw [← Nat.factorization_le_iff_dvd zd (pow_ne_zero 3 zg),
    Nat.factorization_pow, Nat.factorization_gcd za zb]
  rw [← Nat.factorization_le_iff_dvd zd (pow_ne_zero 3 za), Nat.factorization_pow] at ha
  rw [← Nat.factorization_le_iff_dvd zd (pow_ne_zero 3 zb), Nat.factorization_pow] at hb
  intro p
  have h₁ := ha p
  have h₂ := hb p
  simp only [Finsupp.smul_apply, Finsupp.inf_apply, smul_eq_mul] at h₁ h₂ ⊢
  omega

/-- We state the inequality after cubing both sides. -/
public theorem solution (a b : ℤ) (h : a ≠ b)
    (hd : a ^ 2 + a * b + b ^ 2 ∣ a * b * (a + b)) : a * b < |a - b| ^ 3 := by
  let d := a ^ 2 + a * b + b ^ 2
  have ha : d ∣ a ^ 3 := by
    rw [show a ^ 3 = a * d - a * b * (a + b) by unfold d; ring]
    exact dvd_sub (dvd_mul_left _ _) hd
  have hb : d ∣ b ^ 3 := by
    rw [show b ^ 3 = b * d - a * b * (a + b) by unfold d; ring]
    exact dvd_sub (dvd_mul_left _ _) hd
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow] at ha hb
  have diff : a.natAbs.gcd b.natAbs ∣ (a - b).natAbs := by
    have hd' : (↑(a.gcd b) : ℤ) ∣ a - b := dvd_sub (Int.gcd_dvd_left _ _) (Int.gcd_dvd_right _ _)
    simpa only [Int.natAbs_natCast, Int.gcd_def] using Int.natAbs_dvd_natAbs.mpr hd'
  have dv := (common_cube _ _ _ ha hb).trans (pow_dvd_pow_of_dvd diff 3)
  have le : |d| ≤ |a - b| ^ 3 := by
    rw [← Int.natCast_natAbs, ← Int.natCast_natAbs, ← Nat.cast_pow]
    exact_mod_cast Nat.le_of_dvd (pow_pos (Int.natAbs_pos.mpr (sub_ne_zero.mpr h)) 3) dv
  have pos : 0 < (a - b) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h)
  have : a * b < d := by unfold d; nlinarith [sq_nonneg (a + b)]
  exact this.trans_le ((le_abs_self _).trans le)

end Bariz.Turkey.TST2002.P1
