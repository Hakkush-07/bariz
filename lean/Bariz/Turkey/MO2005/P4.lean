module

public import Mathlib.Data.Nat.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Turkey Mathematical Olympiad 2005, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h375200p2070777)

## Restatement

Find all triples of nonnegative integers $(m,n,k)$ satisfying
$$5^m+7^n=k^3.$$

## Solution

The only solution is $(0,1,2)$. Modulo $4$, if $n$ were even the
left hand side would be $2$, impossible for a cube. Thus $n$ is odd.
Modulo $7$, $5^m$ is a nonzero cube, so it is $1$ or $-1$. Hence
$3\mid m$.

Put $b=5^{m/3}$. We have
$$
(k-b)(k^2+kb+b^2)=7^n.
$$
Both factors are positive powers of $7$ or $1$. The second is greater
than $1$. If the first were also divisible by $7$, the second would be
$3b^2\not\equiv0\pmod7$, a contradiction. Thus $k=b+1$.

If $m>0$, reduction modulo $5$ now gives $7^n\equiv1\pmod5$, impossible
for odd $n$. Hence $m=0$, $k=2$ and $n=1$. $\square$
-/

namespace Bariz.Turkey.MO2005.P4

private lemma period {p : ℕ} (x : ZMod p) (t m : ℕ) (h : x ^ t = 1) :
    x ^ m = x ^ (m % t) := by
  conv => lhs; rw [← Nat.mod_add_div m t, pow_add, pow_mul, h, one_pow, mul_one]

private lemma residue {m n k : ℕ} (h : 5 ^ m + 7 ^ n = k ^ 3) :
    n % 2 = 1 ∧ 3 ∣ m := by
  have odd : n % 2 = 1 := by
    have e : (5 : ZMod 4) ^ m + 7 ^ n = k ^ 3 := by
      simpa using congrArg (Nat.cast : ℕ → ZMod 4) h
    rw [show (5 : ZMod 4) = 1 by decide, one_pow, period 7 2 n (by decide)] at e
    by_contra! bad
    rw [show n % 2 = 0 by omega] at e
    exact (by decide : ∀ z : ZMod 4, 1 + 7 ^ 0 ≠ z ^ 3) k e
  have e : (5 : ZMod 7) ^ m + 7 ^ n = k ^ 3 := by
    simpa using congrArg (Nat.cast : ℕ → ZMod 7) h
  rw [show (7 : ZMod 7) = 0 by decide, zero_pow (by omega : n ≠ 0), add_zero,
    period 5 6 m (by decide)] at e
  have check : ∀ i : Fin 6, ∀ z : ZMod 7, 5 ^ i.val = z ^ 3 → 3 ∣ i.val := by decide +kernel
  have d : 3 ∣ m % 6 := check ⟨_, Nat.mod_lt _ (by decide : 0 < 6)⟩ k e
  exact ⟨odd, by omega⟩

private lemma seven {u v n : ℕ} (h : u * v = 7 ^ n) (hv : 1 < v) :
    7 ∣ v := by
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 7)).mp
    (show v ∣ 7 ^ n by rw [← h]; exact dvd_mul_left _ _)
  cases k with
  | zero => simp [hk] at hv
  | succ k => rw [hk, pow_succ]; exact dvd_mul_left _ _

public theorem solution (m n k : ℕ) :
    5 ^ m + 7 ^ n = k ^ 3 ↔ m = 0 ∧ n = 1 ∧ k = 2 := by
  constructor
  · intro h
    obtain ⟨odd, j, rfl⟩ := residue h
    let b := 5 ^ j
    rw [mul_comm 3, pow_mul] at h
    change b ^ 3 + 7 ^ n = k ^ 3 at h
    have hb : 0 < b := Nat.pow_pos (by decide)
    have lt : b < k := (Nat.pow_lt_pow_iff_left (by decide : 3 ≠ 0)).mp (by
      rw [← h]; exact Nat.lt_add_of_pos_right (Nat.pow_pos (by decide)))
    have f : (k - b) * (k ^ 2 + k * b + b ^ 2) = 7 ^ n := by
      obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le lt.le
      rw [hu, Nat.add_sub_cancel_left]
      rw [hu] at h
      linarith only [h]
    have g := seven f (by nlinarith)
    have eq : k = b + 1 := by
      by_contra! bad
      have d := seven (by rw [mul_comm]; exact f : (k ^ 2 + k * b + b ^ 2) * (k - b) = 7 ^ n)
        (by omega)
      have mod7 : k ≡ b [MOD 7] := ((Nat.modEq_iff_dvd' lt.le).mpr d).symm
      have dv : 7 ∣ 3 * b ^ 2 := by
        rw [show 3 * b ^ 2 = b ^ 2 + b * b + b ^ 2 by ring]
        exact ((((mod7.pow 2).add (mod7.mul_right b)).add_right _).dvd_iff (dvd_refl 7)).mp g
      exact (by decide : Nat.Prime 7).coprime_iff_not_dvd.mp
        ((by decide : Nat.Coprime 7 3).mul_right
          (((by decide : Nat.Coprime 7 5).pow_right j).pow_right 2)) dv
    have z : j = 0 := by
      by_contra! bad
      have e : ((5 : ZMod 5) ^ j) ^ 3 + 7 ^ n = (5 ^ j + 1) ^ 3 := by
        rw [eq] at h
        unfold b at h
        simpa using congrArg (Nat.cast : ℕ → ZMod 5) h
      rw [show (5 : ZMod 5) = 0 by decide, zero_pow bad, period 7 4 n (by decide)] at e
      rcases (show n % 4 = 1 ∨ n % 4 = 3 by omega) with e' | e' <;> rw [e'] at e <;> contradiction
    have one : b = 1 := by unfold b; rw [z, pow_zero]
    rw [one] at eq
    have hn : n = 1 := Nat.pow_right_injective (by decide : 2 ≤ 7) (by
      change 7 ^ n = 7
      rw [one, eq] at h
      omega)
    exact ⟨by omega, hn, eq⟩
  · rintro ⟨rfl, rfl, rfl⟩
    decide

end Bariz.Turkey.MO2005.P4
