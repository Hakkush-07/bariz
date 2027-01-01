module

public import Mathlib.Data.Nat.Prime.Basic

/-!
# Turkey Team Selection Test 1992, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h396506p2204936)

## Restatement

Can there be $14$ consecutive positive integers each divisible by at
least one of the primes $2,3,5,7,11$?

## Solution

No. Consider the seven odd numbers in such a block. At most three are
multiples of $3$ and at most two are multiples of $5$. If both bounds
are attained, the first and last odd numbers must both be multiples of
$3$, and one of them must be a multiple of $5$. Thus in all cases at
least three odd numbers remain. Each of $7$ and $11$ can divide at most
one of these, a contradiction. $\square$
-/

namespace Bariz.Turkey.TST1992.P1

private def Clear (n i : ℕ) : Prop :=
  ¬ 3 ∣ n + 2 * i ∧ ¬ 5 ∣ n + 2 * i

private instance (n i : ℕ) : Decidable (Clear n i) := by unfold Clear; infer_instance

private lemma three (n : ℕ) : ∃ i j k : Fin 7, i < j ∧ j < k ∧
    Clear n i ∧ Clear n j ∧ Clear n k := by
  have table : ∀ r : Fin 15, ∃ i j k : Fin 7, i < j ∧ j < k ∧
      Clear r i ∧ Clear r j ∧ Clear r k := by decide +kernel
  obtain ⟨i, j, k, ij, jk, hi, hj, hk⟩ := table ⟨n % 15, Nat.mod_lt _ (by decide)⟩
  have lift (a : Fin 7) (h : Clear (n % 15) a) : Clear n a := by
    unfold Clear at *
    omega
  exact ⟨i, j, k, ij, jk, lift i hi, lift j hj, lift k hk⟩

private lemma once {n p : ℕ} (hp : 7 ≤ p) (cop : Nat.Coprime p 2)
    {i j : Fin 7} (lt : i < j) (hi : p ∣ n + 2 * i.val) (hj : p ∣ n + 2 * j.val) :
    False := by
  have d : p ∣ 2 * (j.val - i.val) := by
    rw [Nat.mul_sub, ← Nat.add_sub_add_left n]
    exact Nat.dvd_sub hj hi
  have := Nat.le_of_dvd (by omega) (cop.dvd_of_dvd_mul_left d)
  omega

public theorem solution : ¬ ∃ b : ℕ, 0 < b ∧ ∀ s : ℕ, s < 14 →
    ∃ p : ℕ, p.Prime ∧ 2 ≤ p ∧ p ≤ 11 ∧ p ∣ b + s := by
  rintro ⟨b, _, h⟩
  obtain ⟨r, hr, odd⟩ : ∃ r : ℕ, r ≤ 1 ∧ ¬ 2 ∣ b + r := ⟨(b + 1) % 2, by omega, by omega⟩
  obtain ⟨i, j, k, ij, jk, hi, hj, hk⟩ := three (b + r)
  have left (t : Fin 7) (ht : Clear (b + r) t) :
      7 ∣ b + r + 2 * t.val ∨ 11 ∣ b + r + 2 * t.val := by
    obtain ⟨p, hp, _, le, hd⟩ := h (r + 2 * t.val) (by omega)
    rw [← Nat.add_assoc] at hd
    have primes : ∀ q : Fin 12, q.val.Prime →
        q.val = 2 ∨ q.val = 3 ∨ q.val = 5 ∨ q.val = 7 ∨ q.val = 11 := by decide
    have := primes ⟨p, by omega⟩ hp
    change p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 at this
    unfold Clear at ht
    rcases this with rfl | rfl | rfl | rfl | rfl <;> omega
  have seven := @once (b + r) 7 (by decide) (by decide)
  have eleven := @once (b + r) 11 (by decide) (by decide)
  have ik : i < k := by omega
  rcases left i hi with a | a <;> rcases left j hj with c | c <;>
    rcases left k hk with d | d <;>
    first | exact seven ij a c | exact seven jk c d | exact seven ik a d
          | exact eleven ij a c | exact eleven jk c d | exact eleven ik a d

end Bariz.Turkey.TST1992.P1
