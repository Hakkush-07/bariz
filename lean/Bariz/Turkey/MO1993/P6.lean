module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.FieldTheory.Finite.Basic

/-!
# Turkey Mathematical Olympiad 1993, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h116383p661116)

## Restatement

Let $n_1,\ldots,n_k,a$ be positive integers satisfying

(i) $\gcd(n_i,n_j)=1$ whenever $i\ne j$,

(ii) $a^{n_i}\equiv1\pmod{n_i}$ for each $i$,

(iii) $n_i\nmid a-1$ for each $i$.

Prove that at least $2^{k+1}-2$ integers $x>1$ satisfy
$$a^x\equiv1\pmod x.$$

## Solution

Call $x$ good if $a^x\equiv1\pmod x$. A product of two coprime good
numbers $u,v$ is good. Indeed, raising the two congruences to the
powers $v,u$ respectively proves the claim modulo each factor.

Since $n_i>1$, it has a least prime factor $p_i$. The order of $a$
modulo $p_i$ divides both $n_i$ and $p_i-1$. These are coprime because
no prime smaller than $p_i$ divides $n_i$. Thus $a\equiv1\pmod{p_i}$,
so $p_i$ is good, and (iii) ensures that $p_i<n_i$.

Choose independently one of $1,p_i,n_i$ for each $i$ and multiply.
The result is good, and its gcd with $n_i$ recovers the choice at $i$.
Discarding $1$ leaves $3^k-1$ distinct solutions. This is at least
$2^{k+1}-2$, since $2^{k+1}\le3^k+1$ by induction. $\square$
-/

namespace Bariz.Turkey.MO1993.P6

open Finset

private def Good (a x : ℕ) : Prop := a ^ x ≡ 1 [MOD x]

private lemma combine {a x y : ℕ} (hx : Good a x) (hy : Good a y)
    (cop : x.Coprime y) : Good a (x * y) := by
  unfold Good at *
  apply (Nat.modEq_and_modEq_iff_modEq_mul cop).mp
  constructor
  · simpa only [pow_mul, one_pow] using hx.pow y
  · rw [mul_comm, pow_mul]
    simpa only [one_pow] using hy.pow x

private lemma least_prime {a n : ℕ} (hn : 0 < n) (h : Good a n) (bad : ¬ n ∣ a - 1) :
    1 < n.minFac ∧ n.minFac < n ∧ Good a n.minFac := by
  let p := n.minFac
  have ne : n ≠ 1 := by rintro rfl; exact bad (one_dvd _)
  have hp : p.Prime := Nat.minFac_prime ne
  have : Fact p.Prime := ⟨hp⟩
  have cop : n.Coprime (p - 1) := by
    apply Nat.coprime_of_dvd
    intro q hq hqn hd
    have lo : p ≤ q := Nat.minFac_le_of_dvd hq.two_le hqn
    have hp' := hp.two_le
    have := Nat.le_of_dvd (by omega : 0 < p - 1) hd
    omega
  have e : (a : ZMod p) ^ n = 1 := by
    unfold Good at h
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr (h.of_dvd (Nat.minFac_dvd n))
  have nonzero : (a : ZMod p) ≠ 0 := by
    intro z
    rw [z, zero_pow hn.ne'] at e
    exact zero_ne_one e
  have order := Nat.eq_one_of_dvd_coprimes cop (orderOf_dvd_of_pow_eq_one e)
    (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nonzero))
  have one := pow_orderOf_eq_one (a : ZMod p)
  rw [order, pow_one] at one
  have eq : 1 ≡ a [MOD p] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using one.symm)
  have lt : p < n := (Nat.minFac_le hn).lt_of_ne fun same ↦ bad (same ▸ eq.dvd')
  refine ⟨hp.one_lt, lt, ?_⟩
  exact (show a ^ p ≡ 1 [MOD p] by simpa only [one_pow] using eq.symm.pow p)

private lemma options {a n : ℕ} (hn : 0 < n) (h : Good a n) (bad : ¬ n ∣ a - 1) :
    ∃ s : Finset ℕ, s.card = 3 ∧ ∀ x ∈ s, 0 < x ∧ x ∣ n ∧ Good a x := by
  obtain ⟨lo, hi, good⟩ := least_prime hn h bad
  refine ⟨{1, n.minFac, n}, ?_, ?_⟩
  · rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · exact fun hx ↦ hi.ne (mem_singleton.mp hx)
    · simp only [mem_insert, mem_singleton]
      omega
  · intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨by decide, one_dvd _, Nat.modEq_one⟩
    · exact ⟨by omega, Nat.minFac_dvd n, good⟩
    exact ⟨hn, dvd_refl _, h⟩

private lemma products {a k : ℕ} (n : Fin k → ℕ) (hn : ∀ i, 0 < n i)
    (cop : ∀ i j, i ≠ j → (n i).Coprime (n j))
    (good : ∀ i, Good a (n i)) (bad : ∀ i, ¬ n i ∣ a - 1)
    (s : Finset (Fin k)) : ∃ t : Finset ℕ, t.card = 3 ^ s.card ∧
      ∀ x ∈ t, 0 < x ∧ x ∣ ∏ i ∈ s, n i ∧ Good a x := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨{1}, by simp, fun x hx ↦ ?_⟩
    obtain rfl := mem_singleton.mp hx
    exact ⟨by decide, one_dvd _, Nat.modEq_one⟩
  | @insert i s hi ih =>
    obtain ⟨t, ht, valid⟩ := ih
    obtain ⟨u, hu, choices⟩ := options (hn i) (good i) (bad i)
    have pair : (n i).Coprime (∏ j ∈ s, n j) :=
      Nat.Coprime.prod_right fun j hj ↦ cop i j (by rintro rfl; contradiction)
    have recover {x y : ℕ} (hx : x ∈ u) (hy : y ∈ t) : (n i).gcd (x * y) = x := by
      have c := (pair.of_dvd_right (valid y hy).2.1).symm
      rw [c.gcd_mul_right_cancel_right, Nat.gcd_eq_right (choices x hx).2.1]
    let mul : ℕ × ℕ → ℕ := fun z ↦ z.1 * z.2
    refine ⟨(u ×ˢ t).image mul, ?_, ?_⟩
    · have inj : Set.InjOn mul (↑(u ×ˢ t)) := by
        rintro ⟨x, y⟩ hxy ⟨v, w⟩ hvw e
        obtain ⟨hx, hy⟩ := mem_product.mp hxy
        obtain ⟨hv, hw⟩ := mem_product.mp hvw
        change x * y = v * w at e
        have ex : x = v := (recover hx hy).symm.trans
          ((congrArg (Nat.gcd (n i)) e).trans (recover hv hw))
        subst v
        exact Prod.ext rfl (Nat.mul_left_cancel (choices x hx).1 e)
      rw [card_image_of_injOn inj, card_product, hu, ht, card_insert_of_notMem hi, pow_succ,
        mul_comm]
    · intro z hz
      obtain ⟨⟨x, y⟩, hxy, rfl⟩ := mem_image.mp hz
      obtain ⟨hx, hy⟩ := mem_product.mp hxy
      obtain ⟨px, dx, gx⟩ := choices x hx
      obtain ⟨py, dy, gy⟩ := valid y hy
      rw [prod_insert hi]
      exact ⟨Nat.mul_pos px py, mul_dvd_mul dx dy, combine gx gy
        ((pair.of_dvd_left dx).of_dvd_right dy)⟩

private lemma count (k : ℕ) : 2 ^ (k + 1) ≤ 3 ^ k + 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ, pow_succ 3]
    have := Nat.one_le_pow k 3 (by decide)
    omega

public theorem solution {a k : ℕ} (_ha : 0 < a) (n : Fin k → ℕ) (hn : ∀ i, 0 < n i)
    (cop : ∀ i j, i ≠ j → (n i).Coprime (n j))
    (good : ∀ i, a ^ n i ≡ 1 [MOD n i]) (bad : ∀ i, ¬ n i ∣ a - 1) :
    ∃ t : Finset ℕ, 2 ^ (k + 1) - 2 ≤ t.card ∧ ∀ x ∈ t, 1 < x ∧ a ^ x ≡ 1 [MOD x] := by
  obtain ⟨t, ht, valid⟩ := products n hn cop good bad univ
  rw [card_univ, Fintype.card_fin] at ht
  refine ⟨t.erase 1, ?_, fun x hx ↦ ?_⟩
  · have := count k
    by_cases h : 1 ∈ t
    · rw [card_erase_of_mem h]
      omega
    rw [erase_eq_of_notMem h]
    omega
  · obtain ⟨ne, mem⟩ := mem_erase.mp hx
    obtain ⟨pos, _, gx⟩ := valid x mem
    exact ⟨by omega, gx⟩

end Bariz.Turkey.MO1993.P6
