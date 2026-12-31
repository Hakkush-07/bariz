module

public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Turkey Mathematical Olympiad 2013, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h564740p3301757)

## Restatement

Let $m$ be a positive integer.

(a) Prove that there are infinitely many positive integers $k$ for which
$1+km^3$ is a perfect cube but $1+kn^3$ is not a perfect cube for any
positive integer $n<m$.

(b) If $m=p^r$, where $p$ is a prime congruent to $2$ modulo $3$ and
$r$ is a positive integer, find all such $k$.

## Solution

For every positive integer $d$, put
$$
k=d(d^2m^6+3dm^3+3).
$$
Then $1+km^3=(dm^3+1)^3$. If $1\le n<m$, we have
$$
(dm^2n)^3<1+kn^3<(dm^2n+1)^3,
$$
since $m^3n^3<m^4n^2$ and $n^3<m^2n$. This proves (a), as $k\ge d$.

In (b) the same formula gives all the answers. Indeed, write
$1+km^3=a^3$. Then $a^3\equiv1\pmod p$. Since $p\equiv2\pmod3$, Fermat's
little theorem gives $a\equiv a^p\equiv a^2\pmod p$, so $a\equiv1\pmod p$.
Thus $a^2+a+1\equiv3\not\equiv0\pmod p$. In
$$
(a-1)(a^2+a+1)=kp^{3r}
$$
the full power $p^{3r}$ must divide $a-1$. Writing $a=dm^3+1$ gives the
claimed expression for $k$. $\square$
-/

namespace Bariz.Turkey.MO2013.P2

@[expose] public def Good (m k : ℕ) : Prop :=
  0 < k ∧ (∃ a : ℕ, 1 + k * m ^ 3 = a ^ 3) ∧
  ∀ n : ℕ, 0 < n → n < m → ¬∃ a : ℕ, 1 + k * n ^ 3 = a ^ 3

@[expose] public def value (m d : ℕ) : ℕ := d * (d ^ 2 * m ^ 6 + 3 * d * m ^ 3 + 3)

private lemma cube (m d : ℕ) : 1 + value m d * m ^ 3 = (d * m ^ 3 + 1) ^ 3 := by
  unfold value
  ring

private lemma works {m d : ℕ} (hd : 0 < d) : Good m (value m d) := by
  refine ⟨by unfold value; positivity, ⟨_, cube m d⟩, ?_⟩
  rintro n hn lt ⟨a, ha⟩
  unfold value at ha
  have hm : 0 < m := by omega
  rcases le_or_gt a (d * m ^ 2 * n) with le | gt
  · nlinarith [Nat.pow_le_pow_left le 3, Nat.zero_le (d * (3 * d * m ^ 3 + 3) * n ^ 3)]
  · have c := Nat.pow_le_pow_left (show d * m ^ 2 * n + 1 ≤ a from gt) 3
    have e := Nat.mul_lt_mul_of_pos_left lt (show 0 < d ^ 2 * m ^ 3 * n ^ 2 by positivity)
    have f := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left lt (by decide : 2 ≠ 0))
      (show 0 < d * n by positivity)
    nlinarith only [e, f, ha, c]

private lemma coprime {a p : ℕ} (hp : p.Prime) (h : p % 3 = 2) (he : (a : ZMod p) ^ 3 = 1) :
    p.Coprime (a ^ 2 + a + 1) := by
  let : Fact p.Prime := ⟨hp⟩
  have ha : (a : ZMod p) = 1 := by
    have e : (a : ZMod p) ^ 2 = a := by
      calc
        (a : ZMod p) ^ 2 = (a : ZMod p) ^ (3 * (p / 3) + 2) := by
          rw [pow_add, pow_mul, he, one_pow, one_mul]
        _ = a := by rw [show 3 * (p / 3) + 2 = p by omega, ZMod.pow_card]
    rw [pow_succ, e, ← sq, e] at he
    exact he
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  have hs := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hs
  rw [ha] at hs
  have h3 : p ∣ 3 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    norm_num at hs ⊢
    exact hs
  rcases (Nat.dvd_prime Nat.prime_three).mp h3 with e | e <;> omega

public theorem solution :
    (∀ m : ℕ, 0 < m → ∀ N : ℕ, ∃ k : ℕ, N < k ∧ Good m k) ∧
    (∀ p r : ℕ, p.Prime → p % 3 = 2 → 0 < r → ∀ k : ℕ,
      Good (p ^ r) k ↔ ∃ d : ℕ, 0 < d ∧ k = value (p ^ r) d) := by
  constructor
  · intro m _ N
    refine ⟨_, ?_, works (m := m) (d := N + 1) (by omega)⟩
    apply Nat.lt_of_lt_of_le (Nat.lt_succ_self N)
    exact Nat.le_mul_of_pos_right _ (by positivity)
  intro p r hp h hr k
  constructor
  · rintro ⟨hk, ⟨a, eq⟩, _⟩
    have hm : 0 < p ^ r := pow_pos hp.pos _
    have dp : p ∣ (p ^ r) ^ 3 :=
      (dvd_pow_self p hr.ne').trans (dvd_pow_self _ (by decide))
    have he : (a : ZMod p) ^ 3 = 1 := by
      have hz := (ZMod.natCast_eq_zero_iff _ _).mpr dp
      rw [← Nat.cast_pow, ← eq, Nat.cast_add, Nat.cast_one, Nat.cast_mul, hz, mul_zero,
        add_zero]
    have co := ((coprime hp h he).pow_left r).pow_left 3
    have ha : 1 < a := by
      by_contra! le
      nlinarith [Nat.pow_le_pow_left le 3, show 0 < k * (p ^ r) ^ 3 by positivity]
    have fact : (a - 1) * (a ^ 2 + a + 1) = k * (p ^ r) ^ 3 := by
      rw [Nat.sub_mul, one_mul, Nat.sub_eq_iff_eq_add (by nlinarith)]
      nlinarith
    obtain ⟨d, hd⟩ := co.dvd_of_dvd_mul_right
      (show (p ^ r) ^ 3 ∣ (a - 1) * (a ^ 2 + a + 1) by rw [fact]; exact dvd_mul_left _ _)
    have ea : a = d * (p ^ r) ^ 3 + 1 := by rw [mul_comm d]; omega
    refine ⟨d, Nat.pos_of_ne_zero (by rintro rfl; simp at ea; omega), ?_⟩
    apply Nat.eq_of_mul_eq_mul_right (show 0 < (p ^ r) ^ 3 by positivity)
    apply Nat.add_left_cancel (n := 1)
    rw [eq, ea, cube]
  · rintro ⟨d, hd, rfl⟩
    exact works hd

end Bariz.Turkey.MO2013.P2
