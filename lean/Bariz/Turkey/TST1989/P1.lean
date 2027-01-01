module

public import Mathlib.Data.PNat.Prime

/-!
# Turkey Team Selection Test 1989, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h553563p3215985)

## Restatement

Find all functions $f:\mathbb Z_{>0}\times\mathbb Z_{>0}\to\mathbb Z_{>0}$
such that for all positive integers $m,k$,
$$
f(m,m)=m,\qquad f(m,k)=f(k,m),\qquad f(m,m+k)=f(m,k).
$$

## Solution

Whenever the arguments differ, subtract the smaller from the larger.
By symmetry and the third identity, this leaves $f$ unchanged. It also
preserves the gcd, since a common divisor divides the difference and
conversely a divisor of the smaller number and the difference divides
their sum.

The sum of the arguments decreases at every step, and both arguments
stay positive. Thus we reach a pair $(d,d)$, where $d=\gcd(m,k)$.
Hence $f(m,k)=f(d,d)=d$. Conversely, the gcd satisfies all three
identities, so it is the unique solution. $\square$
-/

namespace Bariz.Turkey.TST1989.P1

private lemma gcd_add (m k : ℕ+) : m.gcd (m + k) = m.gcd k := by
  rw [add_comm]
  exact PNat.eq (Nat.gcd_add_self_right _ _)

public theorem solution (f : ℕ+ → ℕ+ → ℕ+) :
    ((∀ m, f m m = m) ∧ (∀ m k, f m k = f k m) ∧ (∀ m k, f m (m + k) = f m k)) ↔
      f = PNat.gcd := by
  constructor
  · rintro ⟨diag, sym, step⟩
    funext m k
    induction e : (m : ℕ) + (k : ℕ) using Nat.strong_induction_on generalizing m k with
    | ind n ih =>
      have reduce (x y : ℕ+) (lt : x < y) (sum : (x : ℕ) + (y : ℕ) = n) :
          f x y = x.gcd y := by
        obtain ⟨z, rfl⟩ : ∃ z, y = x + z := ⟨y - x, (PNat.add_sub_of_lt lt).symm⟩
        rw [step, gcd_add]
        apply ih _ _ x z rfl
        rw [PNat.add_coe] at sum
        have := x.pos
        omega
      rcases lt_trichotomy m k with lt | rfl | gt
      · exact reduce m k lt e
      · rw [diag, PNat.gcd_eq_left_iff_dvd.mpr (dvd_refl _)]
      · rw [sym, PNat.gcd_comm]
        exact reduce k m gt ((add_comm _ _).trans e)
  · rintro rfl
    exact ⟨fun _ ↦ PNat.gcd_eq_left_iff_dvd.mpr (dvd_refl _), fun _ _ ↦ PNat.gcd_comm,
      gcd_add⟩

end Bariz.Turkey.TST1989.P1
