module

public import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Turkey EGMO Team Selection Test 2018, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1588895p9840472)

## Restatement

Find all pairs $(m,n)$ of positive integers such that
$$
m^2+n^2=2018(m-n).
$$

## Solution

**Answer.** $(728,390)$ and $(1290,390)$.

Put $p=1009$, $x=m-p$ and $y=n+p$. Then $x^2+y^2=2p^2$ and $y>p$.

We have $p=28^2+15^2$, and $p$ is prime by trial division up to $31$.
Whenever $p\mid x^2+y^2$, we have
$$
p\mid(28x-15y)(28x+15y)=28^2(x^2+y^2)-py^2.
$$
Changing the sign of $x$ if necessary, we may assume $p\mid28x-15y$.
Then $p\mid15x+28y$ as well, since $28(15x+28y)=15(28x-15y)+py$.
Thus we can write
$$
a=\frac{28x-15y}p,\qquad b=\frac{15x+28y}p,
\qquad a^2+b^2=\frac{x^2+y^2}p,
$$
where $a,b$ are integers. Conversely, $x=28a+15b$ and $y=28b-15a$.

Applying this twice reduces the sum of squares to $2$, so the last pair is
$(\pm1,\pm1)$. Undoing the second descent gives
$(|a|,|b|)=(43,13)$ or $(13,43)$. In the first case $|y|\le 28\cdot13+15\cdot43=p$.
In the second case $|y|$ is $1009$ or $1399$, so $y=1399$ and $|x|=281$.
Both resulting pairs satisfy the equation.
$\square$
-/

namespace Bariz.Turkey.GTST2018.P2

private lemma descend {x y k : ℤ} (h : x ^ 2 + y ^ 2 = 1009 * k) :
    ∃ a b : ℤ, a ^ 2 + b ^ 2 = k ∧ y = 28 * b - 15 * a ∧
      (x = 28 * a + 15 * b ∨ -x = 28 * a + 15 * b) := by
  have hp : Prime (1009 : ℤ) := Nat.prime_iff_prime_int.mp (by norm_num : Nat.Prime 1009)
  have hd : (1009 : ℤ) ∣ (28 * x - 15 * y) * (28 * x + 15 * y) :=
    ⟨28 ^ 2 * k - y ^ 2, by linear_combination 784 * h⟩
  obtain ⟨u, hu, a, ha⟩ : ∃ u : ℤ, (x = u ∨ -x = u) ∧ (1009 : ℤ) ∣ 28 * u - 15 * y := by
    rcases hp.dvd_or_dvd hd with h₁ | ⟨t, ht⟩
    · exact ⟨x, Or.inl rfl, h₁⟩
    · exact ⟨-x, Or.inr rfl, -t, by linarith⟩
  let b := 15 * u - 8 * y - 540 * a
  have hb : 15 * u + 28 * y = 1009 * b := by unfold b; linarith
  have hu' : u = 28 * a + 15 * b := by linarith
  have hy : y = 28 * b - 15 * a := by linarith
  refine ⟨a, b, ?_, hy, hu.imp (·.trans hu') (·.trans hu')⟩
  have hs : u ^ 2 + y ^ 2 = 1009 * k := by
    rcases hu with hu | hu <;> rw [← hu] <;> simpa using h
  rw [hu', hy] at hs
  linarith

private lemma small {x y : ℤ} (h : x ^ 2 + y ^ 2 = 2) : x = 1 ∨ x = -1 := by
  have h₁ : x < 2 := by nlinarith [sq_nonneg y]
  have h₂ : -2 < x := by nlinarith [sq_nonneg y]
  have h₃ : x ≠ 0 := by
    intro hx
    have hy : y ^ 2 = 2 := by simpa [hx] using h
    have : y < 2 := by nlinarith
    have : -2 < y := by nlinarith
    have : y = 1 ∨ y = -1 ∨ y = 0 := by omega
    rcases this with h' | h' | h' <;> norm_num [h'] at hy
  omega

public theorem solution {m n : ℤ} (hm : 0 < m) (hn : 0 < n) :
    m ^ 2 + n ^ 2 = 2018 * (m - n) ↔
    (m = 728 ∧ n = 390) ∨ (m = 1290 ∧ n = 390) := by
  constructor
  · intro h
    have hs : (m - 1009) ^ 2 + (n + 1009) ^ 2 = 1009 * 2018 := by linarith
    obtain ⟨a, b, hab, hy, hx⟩ := descend hs
    obtain ⟨u, v, huv, hb, ha⟩ :=
      descend (show a ^ 2 + b ^ 2 = 1009 * 2 by linarith)
    have hu := small huv
    have hv := small ((add_comm _ _).trans huv)
    omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

end Bariz.Turkey.GTST2018.P2
