module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Prod
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Mathematical Olympiad 1999, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h383465p2126816)

## Restatement

How many ordered quadruples of integers $0\le x,y,z,w\le36$ satisfy
$$
x^2+y^2\equiv z^3+w^3\pmod{37}?
$$

## Solution

Work in $\mathbb F_{37}$. Since $6^2=-1$, the invertible substitution
$u=x+6y$, $v=x-6y$ turns the equation into $uv=z^3+w^3$.

For each of the $36$ choices of $u\ne0$ and each pair $(z,w)$ there is
exactly one $v$. For $u=0$, all $37$ choices of $v$ work provided that
$z^3+w^3=0$. If $z=0$ this forces $w=0$. Otherwise $w/z$ can take
exactly three values, since
$$
1+t^3=(t-11)(t-27)(t-36)
$$
in the field. Thus there are $1+36\cdot3=109$ such pairs.
The total is
$$
36\cdot37^2+37\cdot109=53317.
$$
$\square$

## Formalization

The coordinates are residue classes, each represented by a unique integer
from $0$ to $36$.
-/

namespace Bariz.Turkey.MO1999.P1

open Finset

private abbrev K := ZMod 37

private instance : Fact (Nat.Prime 37) := ⟨by decide⟩

private def changeVars : K × K ≃ K × K where
  toFun a := (a.1 + 6 * a.2, a.1 - 6 * a.2)
  invFun b := ((b.1 + b.2) / 2, (b.1 - b.2) / 12)
  left_inv := by
    rintro ⟨x, y⟩
    have h₂ : (2 : K) ≠ 0 := by decide
    have h₁₂ : (12 : K) ≠ 0 := by decide
    apply Prod.ext <;> dsimp <;> field_simp <;> ring
  right_inv := by
    rintro ⟨u, v⟩
    have h₂ : (2 : K) ≠ 0 := by decide
    have h₁₂ : (12 : K) ≠ 0 := by decide
    apply Prod.ext <;> dsimp <;> field_simp <;> ring

private lemma split_zero (f : K → ℕ) (m : ℕ) (h : ∀ u, u ≠ 0 → f u = m) :
    ∑ u, f u = 36 * m + f 0 := by
  rw [← sum_erase_add _ _ (mem_univ 0)]
  have e : ∑ u ∈ univ.erase 0, f u = ∑ _u ∈ (univ : Finset K).erase 0, m :=
    sum_congr rfl (fun u hu ↦ h u (mem_erase.mp hu).1)
  rw [e, sum_const,
    card_erase_of_mem (mem_univ 0), card_univ, ZMod.card, smul_eq_mul]

private lemma squares (c : K) :
    (∑ a : K × K, if a.1 ^ 2 + a.2 ^ 2 = c then 1 else 0) =
      36 + if c = 0 then 37 else 0 := by
  let f (b : K × K) : ℕ := if b.1 * b.2 = c then 1 else 0
  have eq (a : K × K) : (if a.1 ^ 2 + a.2 ^ 2 = c then 1 else 0) = f (changeVars a) := by
    change _ = if (a.1 + 6 * a.2) * (a.1 - 6 * a.2) = c then 1 else 0
    rw [← sq_sub_sq, mul_pow, show (6 : K) ^ 2 = -1 by decide, neg_one_mul, sub_neg_eq_add]
  rw [Fintype.sum_equiv changeVars _ f eq, Fintype.sum_prod_type, split_zero _ 1]
  · simp [f, eq_comm (a := (0 : K)), ZMod.card]
  · intro u hu
    have e := Equiv.sum_comp (Equiv.mulLeft₀ u hu) (fun t ↦ if t = c then (1 : ℕ) else 0)
    simpa [f] using e

private lemma roots (z : K) (hz : z ≠ 0) :
    (∑ w : K, if z ^ 3 + w ^ 3 = 0 then 37 else 0) = 111 := by
  rw [← Equiv.sum_comp (Equiv.mulLeft₀ z hz)]
  have e (t : K) : z ^ 3 + (z * t) ^ 3 = 0 ↔ 1 + t ^ 3 = 0 := by
    rw [show z ^ 3 + (z * t) ^ 3 = z ^ 3 * (1 + t ^ 3) by ring, mul_eq_zero,
      or_iff_right (pow_ne_zero 3 hz)]
  have dist : ∀ t : K, (if 1 + t ^ 3 = 0 then 37 else 0) =
      (if t = 11 then 37 else 0) + (if t = 27 then 37 else 0) +
      (if t = 36 then 37 else 0) := by decide +kernel
  change (∑ t : K, if z ^ 3 + (z * t) ^ 3 = 0 then 37 else 0) = _
  simp_rw [e, dist]
  simp [sum_add_distrib]

private lemma count :
    (∑ a : K × K, if a.1 ^ 3 + a.2 ^ 3 = 0 then 37 else 0) = 4033 := by
  rw [Fintype.sum_prod_type, split_zero _ 111 roots]
  simp

public theorem solution :
    Fintype.card {q : (ZMod 37 × ZMod 37) × (ZMod 37 × ZMod 37) //
      q.1.1 ^ 2 + q.1.2 ^ 2 = q.2.1 ^ 3 + q.2.2 ^ 3} = 53317 := by
  rw [Fintype.card_subtype, card_filter, Fintype.sum_prod_type, sum_comm]
  simp_rw [squares]
  rw [sum_add_distrib, count, sum_const, card_univ, Fintype.card_prod, ZMod.card]
  decide

end Bariz.Turkey.MO1999.P1
