module

public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Turkey EGMO Team Selection Test 2023, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3038033p27345873)

## Restatement

Find all pairs of primes $p,q$ satisfying
$$
p(p^4+p^2+10q)=q(q^2+3).
$$

## Solution

**Answer.** $(p,q)=(2,5)$.

Modulo $5$, the left side is $p(p^2+1)$ by Fermat's little theorem.
For residues $0,\pm1,\pm2$ it takes the values $0,\pm2,0$, respectively.
The corresponding values of $q(q^2+3)$ are $0,\mp1,\mp1$. The only
common residue is $0$, which forces $5\mid q$, so $q=5$.

Now $p^5<5(25+3)=140<3^5$, so $p=2$. This pair indeed works. $\square$
-/

namespace Bariz.Turkey.GTST2023.P2

private lemma residues (a b : ZMod 5) (h : a * (a ^ 4 + a ^ 2 + 10 * b) = b * (b ^ 2 + 3)) :
    b = 0 := by
  have check : ∀ x y : ZMod 5, x * (x ^ 4 + x ^ 2 + 10 * y) = y * (y ^ 2 + 3) → y = 0 := by
    decide +kernel
  exact check a b h

public theorem solution {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    p * (p ^ 4 + p ^ 2 + 10 * q) = q * (q ^ 2 + 3) ↔ p = 2 ∧ q = 5 := by
  constructor
  · intro h
    have h5 := congrArg (fun n : ℕ => (n : ZMod 5)) h
    push_cast at h5
    have dv := (ZMod.natCast_eq_zero_iff q 5).mp (residues p q h5)
    have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hq).mp dv
    subst q
    refine ⟨le_antisymm ?_ hp.two_le, rfl⟩
    by_contra! lt
    have pow := Nat.pow_le_pow_left (show 3 ≤ p by omega) 4
    have := Nat.mul_le_mul (show 3 ≤ p by omega) (show 81 ≤ p ^ 4 + p ^ 2 + 10 * 5 by omega)
    omega
  · rintro ⟨rfl, rfl⟩
    decide

end Bariz.Turkey.GTST2023.P2
