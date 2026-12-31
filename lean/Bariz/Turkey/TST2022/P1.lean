module

public import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime

/-!
# Turkey Team Selection Test 2022, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2800667p24671009)

## Restatement

Find all pairs of primes $(p,q)$ satisfying $2^p=2^{q-2}+q!$.

## Solution

For $q=2,3,5$ the right hand side is $3,8,128$, respectively.
This gives $(p,q)=(3,3),(7,5)$.

Suppose $q\ge7$. Clearly $p>q-2$. Working modulo $7$, we have
$2^p\equiv 2^{q-2}$, hence $p\equiv q-2\pmod 3$. Neither prime is
divisible by $3$, so $q\equiv1\pmod3$.

On the other hand, $2^{q-2}\mid q!$ and $q$ is odd, so
$2^{q-2}\mid (q-1)!$. Recall that the exponent of $2$ in $n!$ is
at most $n-1$, with equality possible only for powers of $2$.
Indeed, writing this exponent as $v(n)$, we have $v(1)=0$,
$v(2m)=m+v(m)$ and $v(2m+1)=v(2m)$, giving the claim by induction.

Hence $q-1$ is a power of $2$, contradicting $3\mid q-1$. $\square$
-/

namespace Bariz.Turkey.TST2022.P1

open Nat

private lemma twos (n : ℕ) (hn : 0 < n) :
    n.factorial.factorization 2 < n ∧
      (n ≤ n.factorial.factorization 2 + 1 → ∃ r : ℕ, n = 2 ^ r) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases one : n = 1
    · subst n
      exact ⟨by simp, fun _ => ⟨0, rfl⟩⟩
    by_cases even : 2 ∣ n
    · obtain ⟨m, rfl⟩ := even
      obtain ⟨lt, extremal⟩ := ih m (by omega) (by omega)
      rw [factorization_factorial_mul prime_two]
      refine ⟨by omega, fun le => ?_⟩
      obtain ⟨r, hr⟩ := extremal (by omega)
      exact ⟨r + 1, by rw [hr, pow_succ']⟩
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      have lt := (ih m (by omega) (by omega)).1
      rw [factorial_succ, factorization_mul (Nat.succ_ne_zero _) (factorial_ne_zero _),
        Finsupp.add_apply, factorization_eq_zero_of_not_dvd even]
      exact ⟨by omega, fun bad => by omega⟩

private lemma period (n : ℕ) : (2 : ZMod 7) ^ n = 2 ^ (n % 3) := by
  calc
    _ = (2 : ZMod 7) ^ (n % 3 + 3 * (n / 3)) := by rw [Nat.mod_add_div]
    _ = _ := by rw [pow_add, pow_mul, show (2 : ZMod 7) ^ 3 = 1 by decide, one_pow, mul_one]

private lemma small {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (e : 2 ^ p = 2 ^ (q - 2) + q.factorial) : q < 7 := by
  by_contra! big
  have gt : q - 2 < p := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (by rw [e]; exact Nat.lt_add_of_pos_right (factorial_pos _))
  have mod7 := congrArg (fun t : ℕ => (t : ZMod 7)) e
  have zero := (ZMod.natCast_eq_zero_iff q.factorial 7).mpr
    (dvd_factorial (by decide) big)
  push_cast at mod7
  rw [zero, add_zero, period, period (q - 2)] at mod7
  have inj : ∀ i j : Fin 3, (2 : ZMod 7) ^ i.val = 2 ^ j.val → i.val = j.val := by decide
  have same := inj ⟨p % 3, by omega⟩ ⟨(q - 2) % 3, by omega⟩ mod7
  change p % 3 = (q - 2) % 3 at same
  have avoid (r : ℕ) (hr : r.Prime) (large : 3 < r) : r % 3 ≠ 0 := by
    intro h
    have := (Nat.dvd_prime hr).mp (Nat.dvd_iff_mod_eq_zero.mpr h)
    omega
  have p3 := avoid p hp (by omega)
  have q3 := avoid q hq (by omega)
  have three : 3 ∣ q - 1 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  have dvd : 2 ^ (q - 2) ∣ q.factorial := by
    apply (Nat.dvd_add_right (dvd_refl _)).mp
    rw [← e]
    exact pow_dvd_pow _ gt.le
  have enough := (prime_two.pow_dvd_iff_le_factorization (factorial_ne_zero _)).mp dvd
  have odd : ¬2 ∣ q := fun h => by
    have := (Nat.dvd_prime hq).mp h
    omega
  have fact : q.factorial = q * (q - 1).factorial := by
    have := factorial_succ (q - 1)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ q)] at this
  rw [fact, factorization_mul hq.ne_zero (factorial_ne_zero _), Finsupp.add_apply,
    factorization_eq_zero_of_not_dvd odd] at enough
  obtain ⟨r, hr⟩ := (twos (q - 1) (by omega)).2 (by omega)
  rw [hr] at three
  exact (by decide : ¬3 ∣ 2) ((by decide : Nat.Prime 3).dvd_of_dvd_pow three)

public theorem solution {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    2 ^ p = 2 ^ (q - 2) + q.factorial ↔ (p = 3 ∧ q = 3) ∨ (p = 7 ∧ q = 5) := by
  constructor
  · intro e
    have check : ∀ t : Fin 7, t.val.Prime → t.val = 2 ∨ t.val = 3 ∨ t.val = 5 := by decide
    rcases check ⟨q, small hp hq e⟩ hq with h | h | h <;> dsimp at h <;> subst q
    · have lo := Nat.pow_le_pow_right (by decide : 0 < 2) hp.two_le
      change 2 ^ p = 3 at e
      omega
    · exact Or.inl ⟨Nat.pow_right_injective (by decide : 2 ≤ 2) e, rfl⟩
    · exact Or.inr ⟨Nat.pow_right_injective (by decide : 2 ≤ 2) e, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

end Bariz.Turkey.TST2022.P1
