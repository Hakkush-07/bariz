module

public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Turkey Mathematical Olympiad 2013, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h564743p3301773)

## Restatement

Find all positive integers $m,n$ satisfying $2^n+n=m!$.

## Solution

**Answer.** $(m,n)=(3,2)$.

For $m\le6$ we have $2^n<720$, hence $n\le9$, and a direct check gives
the stated pair. Suppose $m\ge7$ and put $t=\lfloor m/2\rfloor$. The even
factors of $m!$ give $2^t\mid m!$. If $n\le t$, then $2^n\mid n$, which
is impossible since $0<n<2^n$. Thus $2^t\mid n$, say $n=2^tk$.

We have $2^t\ge2t+1\ge m$ by induction from $t=3$. On the other hand,
$$
2^n<m!\le m^m<(2^m)^m.
$$
Hence $n<m^2$, giving $k<m$. So $k$ divides both $m!$ and $n$, and
therefore $2^n$. This makes $k$, and hence $n$, a power of $2$. But powers
of $2$ have residues $1,2,4$ modulo $7$, no two of which sum to $0$ modulo
$7$. This contradicts $7\mid 2^n+n$. $\square$
-/

namespace Bariz.Turkey.MO2013.P4

private lemma twos (t : ℕ) : 2 ^ t ∣ (2 * t).factorial := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ, Nat.factorial_succ, Nat.factorial_succ, pow_succ']
    exact mul_dvd_mul (by omega) (dvd_mul_of_dvd_right ih _)

private lemma lower {t : ℕ} (ht : 3 ≤ t) : 2 * t + 1 ≤ 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t _ ih => rw [pow_succ]; omega

private lemma residues (n : ℕ) : 2 ^ n % 7 = 1 ∨ 2 ^ n % 7 = 2 ∨ 2 ^ n % 7 = 4 := by
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ, Nat.mul_mod]; omega

public theorem solution (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    2 ^ n + n = m.factorial ↔ m = 3 ∧ n = 2 := by
  constructor
  · intro eq
    have hlt : 2 ^ n < m.factorial := by omega
    by_cases small : m ≤ 6
    · have nlt : n < 10 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
        (hlt.trans_le ((Nat.factorial_le small).trans (by decide)))
      interval_cases m <;> interval_cases n <;> norm_num [Nat.factorial] at *
    let t := m / 2
    have ht : 3 ≤ t := by unfold t; omega
    have dt : 2 ^ t ∣ 2 ^ n + n := by
      rw [eq]
      exact (twos t).trans (Nat.factorial_dvd_factorial (by unfold t; omega))
    have tn : t ≤ n := by
      by_contra! lt
      have dn := (Nat.dvd_add_iff_right (dvd_refl (2 ^ n))).mpr
        ((Nat.pow_dvd_pow 2 lt.le).trans dt)
      exact (Nat.lt_two_pow_self (n := n)).not_ge (Nat.le_of_dvd hn dn)
    obtain ⟨k, hk⟩ := (Nat.dvd_add_iff_right (Nat.pow_dvd_pow 2 tn)).mpr dt
    have km : k < m := by
      have nn : n < m * m := by
        apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
        rw [pow_mul]
        exact hlt.trans_le ((Nat.factorial_le_pow m).trans
          (Nat.pow_le_pow_left Nat.lt_two_pow_self.le m))
      by_contra! le
      have lb := lower ht
      have bd : m ≤ 2 ^ t := by unfold t at *; omega
      exact nn.not_ge (hk ▸ Nat.mul_le_mul bd le)
    have kp : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hk; omega)
    have dk : k ∣ 2 ^ n := by
      apply (Nat.dvd_add_iff_left (show k ∣ n by rw [hk]; exact dvd_mul_left _ _)).mpr
      rw [eq]
      exact Nat.dvd_factorial kp km.le
    obtain ⟨j, _, ej⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp dk
    have ne : n = 2 ^ (t + j) := by rw [pow_add, ← ej, ← hk]
    have d7 : 7 ∣ 2 ^ n + 2 ^ (t + j) := by
      rw [← ne, eq]
      exact Nat.dvd_factorial (by decide) (by omega)
    have := residues n
    have := residues (t + j)
    omega
  · rintro ⟨rfl, rfl⟩
    decide

end Bariz.Turkey.MO2013.P4
