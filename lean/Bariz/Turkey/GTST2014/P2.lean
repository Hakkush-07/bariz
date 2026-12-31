module

public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Turkey EGMO Team Selection Test 2014, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1284755p6769642)

## Restatement

Find all triples $(m,n,p)$ of positive integers such that $p$ is prime and
$$
m^3+7p^2=2^n.
$$

## Solution

**Answer.** $(1,6,3)$.

Modulo $7$ a cube is $0,1$ or $-1$, while the powers of $2$ cycle through
$2,4,1$. Thus $n=3k$. Since $2^n>28$, we have $k\ge2$. Write
$x=2^k$, $A=x-m>0$ and $B=x^2+xm+m^2=A^2+3mx$. Then
$$
AB=7p^2,\qquad B>A^2.
$$

If $p\nmid A$, then $A\mid7$. For $A=1$ we get
$7p^2=1+3mx\equiv1\pmod4$, impossible. For $A=7$ we have
$p^2=49+3m(m+7)$, so $p>7$ and $p^2\equiv3m^2\pmod7$. This is
impossible since nonzero squares modulo $7$ are $1,2,4$.

If $p\mid A$, then $A=p$ since $(2p)^3>7p^2$. Thus
$$
7p=p^2+3m(m+p)\ge p^2+3p+3,
$$
which gives $p\le3$. The equation modulo $3$ rules out $p=2$, so $p=3$,
$m=1$ and $x=4$. The resulting triple works. $\square$
-/

namespace Bariz.Turkey.GTST2014.P2

private lemma period {m n p : ℕ} (h : m ^ 3 + 7 * p ^ 2 = 2 ^ n) : 3 ∣ n := by
  have power : 2 ^ n ≡ 2 ^ (n % 3) [MOD 7] := by
    have he := (show 2 ^ 3 ≡ 1 [MOD 7] by decide).pow (n / 3)
    rw [one_pow, ← pow_mul] at he
    simpa only [← pow_add, Nat.mod_add_div, mul_one] using he.mul_left (2 ^ (n % 3))
  have cube : (m % 7) ^ 3 ≡ 2 ^ (n % 3) [MOD 7] := by
    have he : m % 7 ≡ m [MOD 7] := Nat.mod_mod _ _
    have hz : 7 * p ^ 2 ≡ 0 [MOD 7] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
    rw [← h] at power
    exact (he.pow 3).trans (by simpa using (hz.symm.add_left (m ^ 3)).trans power)
  have test : ∀ i : Fin 7, ∀ j : Fin 3,
      i.val ^ 3 ≡ 2 ^ j.val [MOD 7] → j.val = 0 := by decide
  exact Nat.dvd_of_mod_eq_zero (test ⟨_, Nat.mod_lt m (by decide)⟩
    ⟨_, Nat.mod_lt n (by decide)⟩ cube)

private lemma rulesOutSeven {p m : ℕ} (hp : p.Prime) (hm : 0 < m)
    (he : p ^ 2 = 49 + 3 * m * (m + 7)) : False := by
  have pm : p % 7 ≡ p [MOD 7] := Nat.mod_mod _ _
  have mm : m % 7 ≡ m [MOD 7] := Nat.mod_mod _ _
  have mod : (p % 7) ^ 2 ≡ 3 * (m % 7) ^ 2 [MOD 7] := by
    apply (pm.pow 2).trans
    rw [he, show 49 + 3 * m * (m + 7) = 3 * m ^ 2 + 7 * (7 + 3 * m) by ring]
    have hz := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right 7 (7 + 3 * m))
    simpa using ((Nat.ModEq.refl 3).mul (mm.symm.pow 2)).add hz
  have test : ∀ i j : Fin 7, i.val ^ 2 ≡ 3 * j.val ^ 2 [MOD 7] → i.val = 0 := by decide
  have dv : 7 ∣ p := Nat.dvd_of_mod_eq_zero (test ⟨_, Nat.mod_lt p (by decide)⟩
    ⟨_, Nat.mod_lt m (by decide)⟩ mod)
  have := (hp.dvd_iff_eq (by decide : 7 ≠ 1)).mp dv
  nlinarith

private lemma firstFactor {a m p : ℕ} (hp : p.Prime) (hm : 0 < m) (ha : 0 < a)
    (four : 4 ∣ m + a) (fact : a * (a ^ 2 + 3 * m * (m + a)) = 7 * p ^ 2) :
    a = p := by
  by_cases div : p ∣ a
  · obtain ⟨t, rfl⟩ := div
    have ht : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; simp at ha)
    by_contra! ne
    have two : 2 ≤ t := by
      by_contra! lt
      rw [show t = 1 by omega, mul_one] at ne
      contradiction
    have ar := Nat.pow_le_pow_left (Nat.mul_le_mul_left p two) 3
    have h2 := hp.two_le
    nlinarith [Nat.le_self_pow (by decide : 3 ≠ 0) p, Nat.mul_le_mul_right (p ^ 2) h2,
      Nat.zero_le (p * t * (3 * m * (m + p * t)))]
  have d : a ∣ 7 :=
    ((hp.coprime_iff_not_dvd.mpr div).symm.pow_right 2).dvd_of_dvd_mul_right
      (by rw [← fact]; exact dvd_mul_right _ _)
  rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp d with ha1 | ha7
  · subst a
    have dv := dvd_mul_of_dvd_right four (3 * m)
    have mod : 7 * p ^ 2 % 4 = 1 := by omega
    have pm : p % 4 ≡ p [MOD 4] := Nat.mod_mod _ _
    have test : ∀ i : Fin 4, 7 * i.val ^ 2 % 4 ≠ 1 := by decide
    exact (test ⟨_, Nat.mod_lt p (by decide)⟩
      (Eq.trans ((pm.pow 2).mul_left 7) mod)).elim
  · subst a
    exact (rulesOutSeven hp hm (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 7) fact.symm)).elim

public theorem solution (m n p : ℕ) (hm : 0 < m) (_hn : 0 < n) (hp : p.Prime) :
    m ^ 3 + 7 * p ^ 2 = 2 ^ n ↔ m = 1 ∧ n = 6 ∧ p = 3 := by
  constructor
  · intro h
    obtain ⟨k, rfl⟩ := period h
    rw [mul_comm 3 k, pow_mul] at h
    have h2 := hp.two_le
    have hk : 2 ≤ k := by
      by_contra! lt
      have e := Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ 1 by omega)
      nlinarith [Nat.pow_le_pow_left e 3, Nat.pow_le_pow_left h2 2, Nat.zero_le (m ^ 3)]
    have lt : m < 2 ^ k := (Nat.pow_lt_pow_iff_left (by decide : 3 ≠ 0)).mp (by nlinarith)
    obtain ⟨a, ea⟩ := Nat.exists_eq_add_of_le lt.le
    have ha : 0 < a := by omega
    have four : 4 ∣ m + a := ea ▸ Nat.pow_dvd_pow 2 hk
    rw [ea] at h
    have fact : a * (a ^ 2 + 3 * m * (m + a)) = 7 * p ^ 2 := by nlinarith
    have ap := firstFactor hp hm ha four fact
    subst a
    have eq : p ^ 2 + 3 * m * (m + p) = 7 * p := by
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      rw [fact]; ring
    have eq3 : p = 3 := by
      have pl : p ≤ 3 := by
        by_contra! big
        nlinarith [Nat.mul_le_mul_right p hm]
      have d : 3 ∣ 3 * m * (m + p) := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
      rcases show p = 2 ∨ p = 3 by omega with h | h
      · subst p; omega
      · exact h
    subst p
    have e1 : m = 1 := by nlinarith
    subst m
    have k2 := Nat.pow_right_injective (by decide : 2 ≤ 2) (show 2 ^ k = 2 ^ 2 from ea)
    subst k
    decide
  · rintro ⟨rfl, rfl, rfl⟩
    decide

end Bariz.Turkey.GTST2014.P2
