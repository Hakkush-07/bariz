module

public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.LinearCombination

/-!
# Turkey Junior Mathematical Olympiad 2012, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h512061p2875059)

## Restatement

Find all triples $(x,y,p)$ such that $x,y$ are integers, $p$ is prime and
$$
x^2-3xy+p^2y^2=12p.
$$

## Solution

**Answer.** $(\pm6,0,3)$, $(0,\pm2,3)$, $(6,2,3)$ and $(-6,-2,3)$.

Reducing modulo $3$ gives $x^2+(py)^2\equiv0\pmod3$. As the only square
residues are $0,1$, both $x$ and $py$ are divisible by $3$. Hence
$9\mid12p$, so $p=3$.

Completing the square now gives
$$
(2x-3y)^2+27y^2=144.
$$
Thus $|y|\le2$. For $y=0$ we get $x=\pm6$, while $|y|=1$ would require
$117$ to be a square. For $|y|=2$ the equation reduces to $x(x-3y)=0$.
All the resulting triples work. $\square$
-/

namespace Bariz.Turkey.JMO2012.P1

private lemma squares (x : ℤ) : 3 ∣ x ∧ 3 ∣ x ^ 2 ∨ x ^ 2 % 3 = 1 := by
  have e : x ^ 2 % 3 = (x % 3) ^ 2 % 3 := by
    rw [sq, sq, Int.mul_emod]
  have h := Int.emod_nonneg x (by decide : (3 : ℤ) ≠ 0)
  have l := Int.emod_lt_of_pos x (by decide : (0 : ℤ) < 3)
  have r : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases r with k | k | k <;> rw [k] at e <;> norm_num at e <;> omega

private lemma nonsquare (u : ℤ) : u ^ 2 ≠ 117 := by
  rcases lt_or_ge u (-10) with h | h
  · nlinarith
  rcases le_or_gt u 10 with k | k <;> nlinarith

public theorem solution (x y : ℤ) (p : ℕ) (hp : p.Prime) :
    x ^ 2 - 3 * x * y + (p : ℤ) ^ 2 * y ^ 2 = 12 * p ↔
      p = 3 ∧ ((y = 0 ∧ (x = 6 ∨ x = -6)) ∨
        ((y = 2 ∨ y = -2) ∧ (x = 0 ∨ x = 3 * y))) := by
  constructor
  · intro h
    rw [← mul_pow] at h
    have both : 3 ∣ x ∧ 3 ∣ (p : ℤ) * y := by
      rw [mul_assoc] at h
      rcases squares x with a | a <;> rcases squares (p * y) with b | b <;> omega
    have dp : 3 ∣ p := by
      obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := both
      rw [hu, hv] at h
      have e : 3 * (u ^ 2 - u * y + v ^ 2) = 4 * (p : ℤ) := by
        nlinarith only [h]
      omega
    have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp dp
    subst p
    norm_num at h
    have e : (2 * x - 3 * y) ^ 2 + 27 * y ^ 2 = 144 := by linear_combination 4 * h
    have hy : -2 ≤ y ∧ y ≤ 2 := by
      constructor <;> by_contra! ht <;> nlinarith [sq_nonneg (2 * x - 3 * y)]
    refine ⟨rfl, ?_⟩
    by_cases z : y = 0
    · exact .inl ⟨z, by
        have : (x - 6) * (x + 6) = 0 := by rw [z] at h; nlinarith
        rcases mul_eq_zero.mp this with k | k <;> omega⟩
    have d : y = 2 ∨ y = -2 := by
      by_contra! hh
      have : y = 1 ∨ y = -1 := by omega
      apply nonsquare (2 * x - 3 * y)
      rcases this with rfl | rfl <;> nlinarith
    have : x * (x - 3 * y) = 0 := by rcases d with rfl | rfl <;> nlinarith
    exact .inr ⟨d, (mul_eq_zero.mp this).imp_right sub_eq_zero.mp⟩
  · rintro ⟨rfl, ⟨rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩⟩ <;> norm_num

end Bariz.Turkey.JMO2012.P1
