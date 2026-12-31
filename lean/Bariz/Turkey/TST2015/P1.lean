module

public import Mathlib.Algebra.Group.Even
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2015, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1072719p4670792)

## Restatement

Let $\ell,m,n$ be positive integers and let $p$ be a prime. Prove that if
$$
p^{2\ell-1}m(mn+1)^2+m^2
$$
is a perfect square, then $m$ is a perfect square.

## Solution

Write $m=u^2d$ with $d$ squarefree and put $B=p^{2\ell-1}(mn+1)^2+m$.
As $mB$ is a square, so is $dB$. Thus every prime factor of $d$ divides
$B$ and hence $B-m=p^{2\ell-1}(mn+1)^2$. Since $d\mid m$, we have
$\gcd(d,mn+1)=1$. It follows that $d\mid p$.

Suppose $d=p$. Then $pB$ is a square. But with $t=p^\ell(mn+1)$
we have $t>pm$, and so
$$
t^2<pB=t^2+pm<(t+1)^2.
$$
This is impossible. Therefore $d=1$ and $m=u^2$. $\square$
-/

namespace Bariz.Turkey.TST2015.P1

private lemma gap {t b : ℕ} (h : 0 < b) (lt : b < t) : ¬IsSquare (t ^ 2 + b) := by
  rintro ⟨x, e⟩
  rcases le_or_gt x t with small | big
  · nlinarith [Nat.pow_le_pow_left small 2]
  · nlinarith [Nat.pow_le_pow_left (show t + 1 ≤ x from big) 2]

public theorem solution (ℓ m n p : ℕ) (hl : 0 < ℓ) (hm : 0 < m) (hn : 0 < n)
    (hp : p.Prime) (h : IsSquare (p ^ (2 * ℓ - 1) * m * (m * n + 1) ^ 2 + m ^ 2)) :
    IsSquare m := by
  let B := p ^ (2 * ℓ - 1) * (m * n + 1) ^ 2 + m
  have full : IsSquare (m * B) := by
    rw [show m * B = p ^ (2 * ℓ - 1) * m * (m * n + 1) ^ 2 + m ^ 2 by unfold B; ring]
    exact h
  obtain ⟨u, d, eq, hd⟩ := exists_sq_mul_squarefree m
  have dm : d ∣ m := ⟨u ^ 2, by rw [mul_comm, eq]⟩
  have nonzero : u ^ 2 ≠ 0 := by
    intro zero
    rw [zero, zero_mul] at eq
    omega
  have db : IsSquare (d * B) := by
    apply IsSquare.of_mul_right nonzero _ ⟨u, pow_two u⟩
    rwa [mul_comm _ (u ^ 2), ← mul_assoc, eq]
  have co : d.Coprime (m * n + 1) :=
    ((Nat.coprime_mul_left_add_left 1 m n).mpr (Nat.coprime_one_left _)).symm.of_dvd_left dm
  have dp : d ∣ p := by
    apply (hd.dvd_pow_iff_dvd (by omega : 2 * ℓ - 1 ≠ 0)).mp
    exact (co.pow_right 2).dvd_of_dvd_mul_right
      ((Nat.dvd_add_iff_left dm).mpr (hd.dvd_of_isSquare_mul db))
  rcases (Nat.dvd_prime hp).mp dp with one | pe
  · exact ⟨u, by rw [← eq, one, mul_one, pow_two]⟩
  · let t := p ^ ℓ * (m * n + 1)
    have lt : p * m < t :=
      Nat.mul_lt_mul_of_le_of_lt (Nat.le_self_pow hl.ne' p)
        (Nat.lt_succ_of_le (Nat.le_mul_of_pos_right m hn)) (pow_pos hp.pos _)
    have id : p * B = t ^ 2 + p * m := by
      unfold B t
      rw [mul_add, ← mul_assoc, ← pow_succ', show 2 * ℓ - 1 + 1 = 2 * ℓ by omega,
        mul_comm 2 ℓ, pow_mul, mul_pow]
    rw [pe, id] at db
    exact (gap (Nat.mul_pos hp.pos hm) lt db).elim

end Bariz.Turkey.TST2015.P1
