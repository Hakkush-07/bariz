module

public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Finite.Basic

/-!
# Turkey Team Selection Test 1995, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h417054p2350230)

## Restatement

Let $n$ be a positive integer. Prove that the following conditions are
equivalent.

(i) $n\mid a^n-a$ for every positive integer $a$.

(ii) For every prime divisor $p$ of $n$ we have $p^2\nmid n$ and
$p-1\mid n-1$.

## Solution

Assume (i) and let $p\mid n$ be prime. If $p^2\mid n$, taking $a=p$
gives $p^2\mid p^n-p$. But $n\ge2$, so this would imply $p^2\mid p$.
Next choose a primitive root $g$ modulo $p$. Cancelling $g$ from
$g^n\equiv g\pmod p$ shows $g^{n-1}\equiv1\pmod p$. Its order is $p-1$,
so $p-1\mid n-1$.

Conversely, assume (ii). For each prime divisor $p$ of $n$ we have
$a^n\equiv a\pmod p$. This is immediate if $p\mid a$, and otherwise
follows from Fermat's little theorem and $p-1\mid n-1$. Since $n$ is
squarefree, we obtain $n\mid a^n-a$. $\square$
-/

namespace Bariz.Turkey.TST1995.P5

private lemma period {n p : ℕ} (hn : 0 < n) (hp : p.Prime)
    (h : ∀ a : ℕ, 0 < a → a ≡ a ^ n [MOD p]) : p - 1 ∣ n - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp
    (inferInstance : IsCyclic (ZMod p)ˣ)
  rw [Nat.card_eq_fintype_card, ZMod.card_units] at hg
  rw [← hg]
  apply orderOf_dvd_of_pow_eq_one
  have pos : 0 < g.val.val := by
    by_contra! z
    have zero := ZMod.natCast_zmod_val g.val
    rw [Nat.eq_zero_of_le_zero z, Nat.cast_zero] at zero
    exact g.ne_zero zero.symm
  have e := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (h _ pos)
  rw [Nat.cast_pow, ZMod.natCast_zmod_val, ← Nat.sub_add_cancel hn, pow_succ] at e
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, Units.val_one]
  exact mul_right_cancel₀ g.ne_zero (e.symm.trans (one_mul _).symm)

public theorem solution (n : ℕ) (hn : 0 < n) :
    (∀ a : ℕ, 0 < a → n ∣ a ^ n - a) ↔
      ∀ p : ℕ, p.Prime → p ∣ n → ¬ p ^ 2 ∣ n ∧ p - 1 ∣ n - 1 := by
  constructor
  · intro h p hp hd
    refine ⟨fun sq ↦ ?_, period hn hp (fun a ha ↦ ?_)⟩
    · have lo : 2 ≤ n := hp.two_le.trans (Nat.le_of_dvd hn hd)
      have d := (Nat.dvd_sub_iff_right (Nat.le_self_pow hn.ne' p)
        (pow_dvd_pow p lo)).mp (sq.trans (h p hp.pos))
      have gt : p ^ 1 < p ^ 2 := Nat.pow_lt_pow_right hp.one_lt (by decide)
      rw [pow_one] at gt
      exact gt.not_ge (Nat.le_of_dvd hp.pos d)
    · exact (Nat.modEq_iff_dvd' (Nat.le_self_pow hn.ne' a)).mpr (hd.trans (h a ha))
  · intro h a _
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p k hp hd
    rcases (show k = 0 ∨ k = 1 ∨ 2 ≤ k by omega) with rfl | rfl | le
    · rw [pow_zero]
      exact one_dvd _
    · rw [pow_one] at hd ⊢
      by_cases d : p ∣ a
      · exact Nat.dvd_sub (dvd_pow d hn.ne') d
      obtain ⟨m, hm⟩ := (h p hp hd).2
      have e := ((Nat.ModEq.pow_card_sub_one_eq_one hp
        (hp.coprime_iff_not_dvd.mpr d).symm).pow m).mul_right a
      rw [← pow_mul, ← hm, ← pow_succ, Nat.sub_add_cancel hn, one_pow, one_mul] at e
      exact e.symm.dvd'
    · have sq := (pow_dvd_pow p le).trans hd
      exact ((h p hp (dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) sq)).1 sq).elim

end Bariz.Turkey.TST1995.P5
