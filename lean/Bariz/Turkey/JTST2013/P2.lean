module

public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Turkey JBMO Team Selection Test 2013, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h536619p3082188)

## Restatement

Suppose $p,q,r$ are primes and both $p+q+r$ and $pq+qr+rp+3$ are perfect
squares.

(a) Find all such triples for which $3\nmid p+q+r$.

(b) Do any such triples satisfy $3\mid p+q+r$?

## Solution

**Answer.** In (a) the permutations of $(2,3,11)$, and in (b) yes.

If all three primes were odd, $pq+qr+rp$ would be $3$ modulo $4$.
Indeed, the three products are all $1$ modulo $4$, or one is $1$ and
two are $-1$. Thus the second square would be $2$ modulo $4$.
So one of the primes is $2$.

In (a), suppose none of the primes is $3$. Their residues modulo $3$
are $\pm1$ and cannot all be equal since $3\nmid p+q+r$. Hence two
of the products are $-1$ modulo $3$ and the third is $1$, making the
second square $-1$ modulo $3$, a contradiction.

We may now take $p=2$, $q=3$. Writing the second square as $t^2$ gives
$$
(t-3)(t+3)=5r.
$$
Since $t>3$, one of these positive factors is a multiple of $r$.
Thus $r\le t+3$, so $t^2\le5t+24$, giving $t\le8$. The only value
from $4$ through $8$ yielding a prime $r$ is $8$, with $r=11$.
Indeed the two squares are $16$ and $64$.

For (b), take $(2,11,23)$. The two squares are $36$ and $324$. $\square$
-/

namespace Bariz.Turkey.JTST2013.P2

variable {p q r t : ℕ}

@[expose] public def Squares (p q r : ℕ) : Prop :=
  (∃ s : ℕ, p + q + r = s ^ 2) ∧ (∃ t : ℕ, p * q + q * r + r * p + 3 = t ^ 2)

private lemma two (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (e : p * q + q * r + r * p + 3 = t ^ 2) : p = 2 ∨ q = 2 ∨ r = 2 := by
  have test : ∀ x y z u : ZMod 4, x * y + y * z + z * x + 3 = u ^ 2 →
      2 * x = 0 ∨ 2 * y = 0 ∨ 2 * z = 0 := by decide +kernel
  have even (k : ℕ) (hk : k.Prime) (h : 2 * (k : ZMod 4) = 0) : k = 2 := by
    have d : 4 ∣ 2 * k := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; exact h)
    exact (Nat.prime_dvd_prime_iff_eq Nat.prime_two hk).mp (by omega) |>.symm
  have v := congrArg (fun x : ℕ => (x : ZMod 4)) e
  push_cast at v
  exact (test _ _ _ _ v).imp (even _ hp) (Or.imp (even _ hq) (even _ hr))

private lemma three (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (e : p * q + q * r + r * p + 3 = t ^ 2) (hs : ¬3 ∣ p + q + r) :
    p = 3 ∨ q = 3 ∨ r = 3 := by
  have test : ∀ x y z u : ZMod 3, x * y + y * z + z * x + 3 = u ^ 2 →
      x + y + z ≠ 0 → x = 0 ∨ y = 0 ∨ z = 0 := by decide +kernel
  have div (k : ℕ) (hk : k.Prime) (h : (k : ZMod 3) = 0) : k = 3 :=
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hk).mp
      ((ZMod.natCast_eq_zero_iff _ _).mp h)).symm
  have nz : ((p + q + r : ℕ) : ZMod 3) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp hs
  have v := congrArg (fun x : ℕ => (x : ZMod 3)) e
  push_cast at v nz
  exact (test _ _ _ _ v nz).imp (div _ hp) (Or.imp (div _ hq) (div _ hr))

private lemma last (hr : r.Prime) (e : 5 * r + 9 = t ^ 2) : r = 11 := by
  have gt : 3 < t := by
    have := hr.two_le
    by_contra! le
    nlinarith
  have prod : (t - 3) * (t + 3) = r * 5 := by
    have : t = t - 3 + 3 := by omega
    nlinarith
  have le : r ≤ t + 3 := by
    rcases hr.dvd_mul.mp (show r ∣ (t - 3) * (t + 3) from ⟨5, prod⟩) with h | h
    · have := Nat.le_of_dvd (by omega) h
      omega
    · exact Nat.le_of_dvd (by omega) h
  have bound : t ≤ 8 := by by_contra! big; nlinarith
  have ne : r ≠ 8 := by rintro rfl; norm_num at hr
  interval_cases t <;> norm_num at e <;> omega

@[expose] public def Answer (p q r : ℕ) : Prop :=
  (p = 2 ∧ q = 3 ∧ r = 11) ∨ (p = 2 ∧ q = 11 ∧ r = 3) ∨
  (p = 3 ∧ q = 2 ∧ r = 11) ∨ (p = 11 ∧ q = 2 ∧ r = 3) ∨
  (p = 3 ∧ q = 11 ∧ r = 2) ∨ (p = 11 ∧ q = 3 ∧ r = 2)

public theorem solution :
    (∀ p q r : ℕ, p.Prime → q.Prime → r.Prime →
      (Squares p q r ∧ ¬3 ∣ p + q + r ↔ Answer p q r)) ∧
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ Squares p q r ∧ 3 ∣ p + q + r := by
  constructor
  · intro p q r hp hq hr
    constructor
    · rintro ⟨⟨_, t, e⟩, h⟩
      have h₂ := two hp hq hr e
      have h₃ := three hp hq hr e h
      have a : 5 * p + 9 = t ^ 2 → p = 11 := last hp
      have b : 5 * q + 9 = t ^ 2 → q = 11 := last hq
      have c : 5 * r + 9 = t ^ 2 → r = 11 := last hr
      unfold Answer
      rcases h₂ with e₂ | e₂ | e₂ <;> rcases h₃ with e₃ | e₃ | e₃ <;>
        subst_vars <;> norm_num at * <;> first | apply a | apply b | apply c
      all_goals linarith only [e]
    · rintro (⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
          ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩) <;>
        exact ⟨⟨⟨4, rfl⟩, ⟨8, rfl⟩⟩, by decide⟩
  · exact ⟨2, 11, 23, by decide, by decide, by decide, ⟨⟨6, rfl⟩, ⟨18, rfl⟩⟩, by decide⟩

end Bariz.Turkey.JTST2013.P2
