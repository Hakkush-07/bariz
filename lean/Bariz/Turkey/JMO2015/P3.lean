module

public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Turkey Junior Mathematical Olympiad 2015, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1171269p5626359)

## Restatement

Find all pairs $(p,n)$, with $p$ prime and $n$ a positive integer, satisfying
$$
p^3-2p^2+p+1=3^n.
$$

## Solution

**Answer.** $(2,1)$ and $(5,4)$.

The equation is $p(p-1)^2+1=3^n$. If $p=2$, this gives $n=1$.
Otherwise $p$ is odd, so reducing modulo $4$ gives $n=2k$.
Put $a=3^k$. Then
$$
p(p-1)^2=(a-1)(a+1).
$$
One of $a-1,a+1$ is a multiple of $p$, say $pr$. The other is
$pr+2$ or $pr-2$, so $(p-1)^2=r(pr\pm2)$. Reducing modulo $p$ gives
$p\mid 2r-1$ or $p\mid 2r+1$. In either case $p\le2r+1$. Hence
$$
r(pr-2)\le(p-1)^2\le2r(p-1),
$$
so $r\le2$ and $p\le5$. The prime $3$ is impossible modulo $3$,
while $p=5$ gives $3^n=81$. Both listed pairs work. $\square$
-/

namespace Bariz.Turkey.JMO2015.P3

private lemma small {p a : ℕ} (hp : p.Prime) (ha : 1 < a)
    (h : p * (p - 1) ^ 2 = (a - 1) * (a + 1)) : p ≤ 5 := by
  have pos := hp.two_le
  obtain ⟨r, hr, eq⟩ : ∃ r : ℕ, 0 < r ∧
      ((p - 1) ^ 2 = r * (p * r + 2) ∨ (p - 1) ^ 2 + 2 * r = r * (p * r)) := by
    rcases hp.dvd_mul.mp (show p ∣ (a - 1) * (a + 1) by rw [← h]; exact dvd_mul_right ..)
        with ⟨r, he⟩ | ⟨r, he⟩
    · refine ⟨r, Nat.pos_of_mul_pos_left (by omega : 0 < p * r), Or.inl ?_⟩
      apply Nat.mul_left_cancel hp.pos
      rw [h, ← mul_assoc p r, ← he]
      rw [show a - 1 + 2 = a + 1 by omega]
    · refine ⟨r, Nat.pos_of_mul_pos_left (by omega : 0 < p * r), Or.inr ?_⟩
      apply Nat.mul_left_cancel hp.pos
      rw [mul_add, h, ← he]
      rw [show p * (2 * r) = 2 * (a + 1) by rw [he]; ring]
      nlinarith [congrArg (· * (a + 1)) (show a - 1 + 2 = a + 1 by omega)]
  have id : (p - 1) ^ 2 + 2 * p = p ^ 2 + 1 := by
    obtain ⟨u,hu⟩ : ∃ u, p = u + 1 := ⟨p - 1, by omega⟩
    rw [hu, Nat.add_sub_cancel]
    ring
  have bound : p ≤ 2 * r + 1 := by
    rcases eq with h₁ | h₂
    · have hd : p ∣ 2 * r - 1 := by
        apply (Nat.dvd_add_iff_left (dvd_mul_right p (r ^ 2 + 2))).mpr
        rw [show 2 * r - 1 + p * (r ^ 2 + 2) = p * p by
          nlinarith [show 2 * r - 1 + 1 = 2 * r by omega]]
        exact dvd_mul_right ..
      have := Nat.le_of_dvd (by omega : 0 < 2 * r - 1) hd
      omega
    · apply Nat.le_of_dvd (by omega)
      apply (Nat.dvd_add_iff_left (dvd_mul_right p p)).mpr
      rw [show 2 * r + 1 + p * p = p * (r ^ 2 + 2) by nlinarith]
      exact dvd_mul_right ..
  have up : (p - 1) ^ 2 ≤ 2 * r * (p - 1) := by
    rw [sq]
    exact Nat.mul_le_mul_right _ (by omega)
  have low : r * (p * r) ≤ (p - 1) ^ 2 + 2 * r := by rcases eq with e | e <;> nlinarith
  have ht : r ≤ 2 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < p * r by positivity)
    nlinarith [congrArg (2 * r * ·) (show p - 1 + 1 = p by omega)]
  omega

public theorem solution (p n : ℕ) (hp : p.Prime) (hn : 0 < n) :
    p * (p - 1) ^ 2 + 1 = 3 ^ n ↔ (p = 2 ∧ n = 1) ∨ (p = 5 ∧ n = 4) := by
  constructor
  · intro h
    by_cases two : p = 2
    · subst p
      exact Or.inl ⟨rfl, Nat.pow_right_injective (by decide : 2 ≤ 3) h.symm⟩
    have parity : Even n := by
      obtain ⟨s, hs⟩ := hp.odd_of_ne_two two
      have mod : 3 ^ n ≡ 1 [MOD 4] := by
        rw [← h, show p - 1 = 2 * s by omega, mul_pow]
        have eq : p * (2 ^ 2 * s ^ 2) + 1 = 1 + 4 * (p * s ^ 2) := by ring
        rw [eq]
        simp [Nat.ModEq]
      rcases Nat.even_or_odd n with e | ⟨k, hk⟩
      · exact e
      · rw [hk, pow_succ, pow_mul] at mod
        have e : (3 ^ 2) ^ k ≡ 1 [MOD 4] := by
          simpa using (show 3 ^ 2 ≡ 1 [MOD 4] by decide).pow k
        exact False.elim ((by decide : ¬1 ≡ 1 * 3 [MOD 4]) (mod.symm.trans (e.mul_right 3)))
    obtain ⟨k, hk⟩ := parity
    have ha : 1 < 3 ^ k := one_lt_pow₀ (by decide) (by omega)
    rw [hk, pow_add] at h
    have bound := small hp ha (by
      nlinarith [congrArg (· * (3 ^ k + 1)) (show 3 ^ k - 1 + 1 = 3 ^ k by omega)])
    have prime : p = 3 ∨ p = 5 := by
      have := hp.two_le
      have := hp.odd_of_ne_two two
      rw [Nat.odd_iff] at this
      omega
    rcases prime with rfl | rfl
    · have d := dvd_pow_self 3 hn.ne'
      rw [hk, pow_add, ← h] at d
      exact (by decide : ¬3 ∣ 13) d |>.elim
    · rw [← pow_add, ← hk] at h
      exact Or.inr ⟨rfl, Nat.pow_right_injective (by decide : 2 ≤ 3) h.symm⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

end Bariz.Turkey.JMO2015.P3
