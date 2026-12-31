module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2018, Problem 8

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1810414p12057788)

## Restatement

An $m$-tuple $(x_1,\ldots,x_m)$, with $m\ge3$, is an arithmetic progression
modulo $n$ if $x_{i+1}-x_i\equiv x_i-x_{i-1}\pmod n$ for $2\le i<m$.

Let $p\ge5$ be prime and let $1<a<p-1$ be an integer. The positive powers
of $a$ have $k$ distinct remainders modulo $p$. Prove that if these
remainders can be arranged in an arithmetic progression modulo $p$, then
$k=p-1$.

## Solution

Write the progression as $x_i=b+id$ for $0\le i<k$, where $d\ne0$ modulo
$p$. We have $k\le p-1$ since no term is zero. Multiplying by $a$ permutes
the remainders. In the resulting order
$$
ax_0,ax_1,\ldots,ax_{k-1},
$$
every term except the last has a successor obtained by adding $ad$.

Suppose $k\le p-2$. Take $r=\max(0,k-a)$. Since $2\le a\le p-2$, we have
$$
0\le r<r+1<k\le r+a<r+1+a<p.
$$
Thus neither $x_r$ nor $x_{r+1}$ has a successor in the new order.
Indeed, adding $ad$ gives the terms of the extended progression at
indices $r+a$ and $r+1+a$, and the first $p$ terms are distinct modulo $p$.
This is impossible, so $k=p-1$. $\square$
-/

namespace Bariz.Turkey.TST2018.P8

variable {p : ℕ} [Fact p.Prime]

private lemma distinct (b d : ZMod p) (hd : d ≠ 0) {i j : ℕ} (hi : i < p) (hj : j < p)
    (h : b + i * d = b + j * d) : i = j := by
  have e := mul_right_cancel₀ hd (add_left_cancel h)
  simpa only [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] using congrArg ZMod.val e

public theorem solution (hp : 5 ≤ p) (a k : ℕ) (ha : 1 < a) (ha' : a < p - 1)
    (hk : 3 ≤ k) (b d : ZMod p) (hd : d ≠ 0)
    (terms : ∀ z : ZMod p, (∃ i : ℕ, i < k ∧ z = b + i * d) ↔
      ∃ n : ℕ, 0 < n ∧ z = (a : ZMod p) ^ n) :
    k = p - 1 := by
  have nz : (a : ZMod p) ≠ 0 := by
    intro eq
    have h := ZMod.val_natCast_of_lt (show a < p by omega)
    rw [eq, ZMod.val_zero] at h
    omega
  have bound : k < p := by
    by_contra! h
    let i := (-b / d).val
    have e : (0 : ZMod p) = b + i * d := by
      unfold i
      rw [ZMod.natCast_zmod_val, div_mul_cancel₀ _ hd, add_neg_cancel]
    obtain ⟨n, _, hn⟩ := (terms 0).mp ⟨i, (ZMod.val_lt _).trans_le h, e⟩
    exact pow_ne_zero n nz hn.symm
  -- Only the last term in the multiplied progression can lack a successor.
  have last (i : ℕ) (hi : i < k) (lo : k ≤ i + a) (endLt : i + a < p) :
      b + i * d = (a : ZMod p) * (b + ((k - 1 : ℕ) : ZMod p) * d) := by
    obtain ⟨n, hn, e⟩ := (terms _).mp ⟨i, hi, rfl⟩
    obtain ⟨j, hj, ej⟩ := (terms ((a : ZMod p) ^ (n - 1 + (p - 1)))).mpr
      ⟨n - 1 + (p - 1), by omega, rfl⟩
    rw [pow_add, ZMod.pow_card_sub_one_eq_one nz, mul_one] at ej
    have he : b + i * d = (a : ZMod p) * (b + j * d) := by
      rw [e, ← ej, ← pow_succ', Nat.sub_add_cancel hn]
    by_cases final : j = k - 1
    · exact final ▸ he
    obtain ⟨m, hm, em⟩ := (terms _).mp ⟨j + 1, by omega, rfl⟩
    obtain ⟨t, ht, et⟩ := (terms ((a : ZMod p) ^ (m + 1))).mpr ⟨m + 1, by omega, rfl⟩
    have bad : b + (↑(i + a : ℕ) : ZMod p) * d = b + t * d := by
      rw [← et, pow_succ', ← em, Nat.cast_add, Nat.cast_add, Nat.cast_one, add_mul,
        ← add_assoc, he]
      ring
    have := distinct b d hd endLt (by omega : t < p) bad
    omega
  by_contra h
  let r := k - a
  have e₁ := last r (by unfold r; omega) (by unfold r; omega) (by unfold r; omega)
  have e₂ := last (r + 1) (by unfold r; omega) (by unfold r; omega) (by unfold r; omega)
  have := distinct b d hd (by unfold r; omega : r < p)
    (by unfold r; omega : r + 1 < p) (e₁.trans e₂.symm)
  omega

end Bariz.Turkey.TST2018.P8
