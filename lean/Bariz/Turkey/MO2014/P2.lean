module

public import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Turkey Mathematical Olympiad 2014, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h614260p3655082)

## Restatement

Find all triples of positive integers $(x,y,z)$ satisfying
$$
x^3=3^y7^z+8.
$$

## Solution

**Answer.** $(11,3,2)$.

Modulo $3$, we get $x\equiv2$. Since $x>2$, put $x=3t+2$ with $t\ge1$.
Then
$$
3^y7^z=(x-2)(x^2+2x+4)=9tU,\qquad U=3t^2+6t+4.
$$
As $U\equiv1\pmod3$ and $U>1$, $U$ is a positive power of $7$. Hence
$7\nmid t$, since otherwise $U\equiv4\pmod7$. Thus $3t$ is a power of
$3$ and $t$ is odd.

Now $U=3(t+1)^2+1\equiv1\pmod4$, so its exponent of $7$ is even.
Write $U=a^2$ with $a$ a positive power of $7$. Then
$$
(a-2)(a+2)=3t(t+2).
$$
Since $a\equiv1\pmod3$, we have $3t\mid a+2$. Consequently
$$
(3t-2)^2\le a^2=3t^2+6t+4,
$$
giving $t\le3$. Only $t=3$ is possible, since $t$ is odd and $t=1$
gives $U=13$. Finally $11^3-8=3^3\cdot7^2$. $\square$
-/

namespace Bariz.Turkey.MO2014.P2

private lemma first {x y z : ℕ} (hy : 0 < y) (eq : x ^ 3 = 3 ^ y * 7 ^ z + 8) :
    ∃ t : ℕ, 0 < t ∧ x = 3 * t + 2 := by
  have d : 3 ∣ 3 ^ y * 7 ^ z := dvd_mul_of_dvd_left (dvd_pow_self _ hy.ne') _
  have md : x ^ 3 % 3 = 2 := by omega
  rw [Nat.pow_mod] at md
  have r : x % 3 = 2 := by
    have cases := Nat.mod_lt x (by decide : 0 < 3)
    interval_cases x % 3 <;> first | decide | exact absurd md (by decide)
  have lt : 2 < x := by
    by_contra! le
    have up := Nat.pow_le_pow_left le 3
    have pos : 0 < 3 ^ y * 7 ^ z := by positivity
    omega
  exact ⟨x / 3, by omega, by omega⟩

private lemma seventh {t y z : ℕ} (ht : 0 < t)
    (eq : 9 * t * (3 * t ^ 2 + 6 * t + 4) = 3 ^ y * 7 ^ z) :
    (3 * t ∣ 3 ^ y) ∧ ∃ j : ℕ, 0 < j ∧ 3 * t ^ 2 + 6 * t + 4 = 7 ^ j := by
  let U := 3 * t ^ 2 + 6 * t + 4
  have h7 : Nat.Prime 7 := by decide
  have du : U ∣ 3 ^ y * 7 ^ z := eq ▸ dvd_mul_left U _
  have co : U.Coprime 3 :=
    (Nat.prime_three.coprime_iff_not_dvd.mpr (by unfold U; omega)).symm
  obtain ⟨j, _, e⟩ := (Nat.dvd_prime_pow h7).mp ((co.pow_right y).dvd_of_dvd_mul_left du)
  have jpos : 0 < j := by
    by_contra! h
    rw [show j = 0 by omega, pow_zero] at e
    unfold U at e
    omega
  have not7 : ¬7 ∣ t := by
    intro d
    have q : 7 ∣ U := e.symm ▸ dvd_pow_self 7 jpos.ne'
    have d' : 7 ∣ 3 * t ^ 2 + 6 * t :=
      dvd_add (dvd_mul_of_dvd_right (d.trans (dvd_pow_self _ (by decide : 2 ≠ 0))) _)
        (dvd_mul_of_dvd_right d _)
    exact (by decide : ¬7 ∣ 4) ((Nat.dvd_add_iff_right d').mpr q)
  have co' : (3 * t).Coprime 7 :=
    (h7.coprime_iff_not_dvd.mpr (fun h => (h7.dvd_mul.mp h).elim
      (by decide : ¬7 ∣ 3) not7)).symm
  have dt : 3 * t ∣ 3 ^ y * 7 ^ z := by
    rw [← eq]
    exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul_right (by decide : 3 ∣ 9) t) _
  exact ⟨(co'.pow_right z).dvd_of_dvd_mul_right dt, j, jpos, e⟩

private lemma forceThree {t y j : ℕ} (ht : 0 < t) (dt : 3 * t ∣ 3 ^ y) (hj : 0 < j)
    (eq : 3 * t ^ 2 + 6 * t + 4 = 7 ^ j) : t = 3 := by
  have odd : t % 2 = 1 := by
    have d : t ∣ 3 ^ y := (dvd_mul_left t 3).trans dt
    have ne : ¬2 ∣ t := fun h =>
      (by decide : ¬2 ∣ 3) (Nat.prime_two.dvd_of_dvd_pow (h.trans d))
    omega
  have even : Even j := by
    have md : 7 ^ j % 4 = 1 := by
      obtain ⟨u, hu⟩ := Nat.odd_iff.mpr odd
      rw [← eq, hu, show 3 * (2*u+1)^2 + 6 * (2*u+1) + 4 =
        4 * (3 * (u+1)^2) + 1 by ring]
      omega
    rcases Nat.even_or_odd j with e | ⟨v, rfl⟩
    · exact e
    have e := ((show 7 ^ 2 ≡ 1 [MOD 4] by decide).pow v).mul_right 7
    rw [← pow_mul, ← pow_succ, one_pow, one_mul] at e
    have bad : 1 ≡ 7 [MOD 4] := (show 7 ^ (2 * v + 1) ≡ 1 [MOD 4] from md).symm.trans e
    exact absurd bad (by decide)
  obtain ⟨k, rfl⟩ := even
  let a := 7 ^ k
  have high : 7 ≤ a := Nat.le_self_pow (by omega : k ≠ 0) 7
  have rem : a ≡ 1 [MOD 3] := by simpa [a] using (show 7 ≡ 1 [MOD 3] by decide).pow k
  have co : (a - 2).Coprime 3 :=
    (Nat.prime_three.coprime_iff_not_dvd.mpr (by unfold Nat.ModEq at rem; omega)).symm
  have sq : 3 * t ^ 2 + 6 * t + 4 = a ^ 2 := by
    rw [eq, pow_add]; exact (pow_two _).symm
  have factor : (a + 2) * (a - 2) = 3 * t * (t + 2) := by
    have h : a - 2 + 2 = a := by omega
    nlinarith [congrArg (fun z : ℕ => (a + 2) * z) h]
  have le : 3 * t ≤ a + 2 := by
    apply Nat.le_of_dvd (by omega)
    apply ((co.pow_right y).symm.of_dvd_left dt).dvd_of_dvd_mul_right
    rw [factor]
    exact dvd_mul_right _ _
  have bound : t ≤ 3 := by
    by_contra! big
    nlinarith [Nat.pow_le_pow_left le 2,
      Nat.pow_le_pow_left (show 3 * t - 2 ≤ a by omega) 2,
      show 3 * t - 2 + 2 = 3 * t by omega]
  have notOne : t ≠ 1 := by
    rintro rfl
    nlinarith
  omega

public theorem solution (x y z : ℕ) (_hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    x ^ 3 = 3 ^ y * 7 ^ z + 8 ↔ x = 11 ∧ y = 3 ∧ z = 2 := by
  constructor
  · intro h
    obtain ⟨t, ht, rfl⟩ := first hy h
    obtain ⟨dt, j, hj, eq⟩ := seventh (y := y) (z := z) ht (by linarith)
    have et := forceThree ht dt hj eq
    subst t
    have value : 3 ^ y * 7 ^ z = 1323 := by linarith
    have by' : y ≤ 3 := by
      by_contra! large
      have d := dvd_mul_of_dvd_left (Nat.pow_dvd_pow 3 large) (7 ^ z)
      rw [value] at d
      exact (by decide : ¬3 ^ 4 ∣ 1323) d
    have bz : z ≤ 2 := by
      by_contra! large
      have d := dvd_mul_of_dvd_right (Nat.pow_dvd_pow 7 large) (3 ^ y)
      rw [value] at d
      exact (by decide : ¬7 ^ 3 ∣ 1323) d
    interval_cases y <;> interval_cases z <;> first | decide | exact absurd value (by decide)
  · rintro ⟨rfl, rfl, rfl⟩
    decide

end Bariz.Turkey.MO2014.P2
