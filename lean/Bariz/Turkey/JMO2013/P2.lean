module

public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Zify
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime

/-!
# Turkey Junior Mathematical Olympiad 2013, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h564830p3302608)

## Restatement

Find all primes $p,q,r$ satisfying
$$
p^4+2p+q^4+q^2=r^2+4q^3+1.
$$

## Solution

**Answer.** $(p,q,r)=(2,5,13)$.

Reduction modulo $2$ shows that $p$ and $r$ have opposite parity.
If $r=2$, then $p\ge3$ and
$$
p^4+2p=5+4q^3-q^4-q^2.
$$
For $q\ge4$ the right hand side is at most $5$, and for $q=2,3$ it is
$17,23$ respectively. Neither is possible.

Thus $p=2$ and $r^2=q^4-4q^3+q^2+19$. For $q\ge6$ this lies strictly
between $(q^2-2q-2)^2$ and $(q^2-2q-1)^2$, as the two gaps are
$q^2-8q+15$ and $q^2+4q-18$. For $q=2,3,5$ the values are $7,1,169$,
respectively, giving only $q=5$, $r=13$. $\square$
-/

namespace Bariz.Turkey.JMO2013.P2

public theorem solution (p q r : ℕ) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) :
    p ^ 4 + 2 * p + q ^ 4 + q ^ 2 = r ^ 2 + 4 * q ^ 3 + 1 ↔
    p = 2 ∧ q = 5 ∧ r = 13 := by
  constructor
  · intro e
    have hq2 := hq.two_le
    have hr2 := hr.two_le
    have pe : p = 2 := by
      rcases hp.eq_two_or_odd with h | h
      · exact h
      rcases hr.eq_two_or_odd with he | ho
      · subst r
        have pl : 3 ≤ p := by have := hp.two_le; omega
        have p4 := Nat.pow_le_pow_left pl 4
        by_cases big : 4 ≤ q
        · nlinarith [Nat.mul_le_mul_right (q ^ 3) big]
        · interval_cases q <;> norm_num at e p4 <;> omega
      · have he := ((show p ≡ 1 [MOD 2] from h).pow 4)
        have re := ((show r ≡ 1 [MOD 2] from ho).pow 2)
        have qe : q ^ 4 ≡ q ^ 2 [MOD 2] := by
          rcases Nat.mod_two_eq_zero_or_one q with a | a
          · have z : q ≡ 0 [MOD 2] := a
            exact (z.pow 4).trans (z.pow 2).symm
          · have z : q ≡ 1 [MOD 2] := a
            exact (z.pow 4).trans (z.pow 2).symm
        unfold Nat.ModEq at *
        omega
    subst p
    have qs : q ≤ 5 := by
      by_contra! big
      have l : q ^ 2 < r + 2 * q + 2 := by
        by_contra! le
        zify at e big le
        have hsq : (r : ℤ) ^ 2 ≤ ((q : ℤ) ^ 2 - 2 * q - 2) ^ 2 := by
          apply pow_le_pow_left₀ <;> nlinarith
        nlinarith
      have u : r + 2 * q + 1 < q ^ 2 := by
        by_contra! le
        zify at e big le
        have hsq : ((q : ℤ) ^ 2 - 2 * q - 1) ^ 2 ≤ (r : ℤ) ^ 2 := by
          apply pow_le_pow_left₀ <;> nlinarith
        nlinarith
      omega
    interval_cases q <;> norm_num at *
    · rcases le_or_gt r 2 <;> nlinarith
    · nlinarith
    · rcases lt_trichotomy r 13 with lt | eq | gt
      · nlinarith
      · exact eq
      · nlinarith
  · rintro ⟨rfl, rfl, rfl⟩
    decide

end Bariz.Turkey.JMO2013.P2
