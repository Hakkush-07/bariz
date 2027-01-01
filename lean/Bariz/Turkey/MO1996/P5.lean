module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.GroupTheory.Coset.Card

/-!
# Turkey Mathematical Olympiad 1996, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h421474p2381071)

## Restatement

Prove that for each positive integer $n$,
$$
n!\mid \prod_{k=0}^{n-1}(2^n-2^k).
$$

## Solution

Count ordered bases of $\mathbb F_2^n$. Once $k$ independent vectors have
been chosen, their span contains exactly $2^k$ vectors. This leaves
$2^n-2^k$ choices for the next vector, giving the product in the problem.

Each unordered basis has exactly $n!$ orderings, proving the divisibility.
$\square$

## Formalization

The ordered bases are the invertible matrices, and the permutations of
the standard basis form a subgroup. We use Lagrange's theorem.
-/

namespace Bariz.Turkey.MO1996.P5

open Matrix

public theorem solution (n : ℕ) :
    n.factorial ∣ ∏ k ∈ Finset.range n, (2 ^ n - 2 ^ k) := by
  let f : Equiv.Perm (Fin n) →* GL (Fin n) (ZMod 2) := permMatrixHom.toHomUnits
  have inj : Function.Injective f := by
    intro σ τ he
    have eq : σ⁻¹.permMatrix (ZMod 2) = τ⁻¹.permMatrix (ZMod 2) := congrArg Units.val he
    have e := PEquiv.toMatrix_injective eq
    apply inv_injective
    apply Equiv.ext
    intro i
    exact Option.some.inj (congrArg (fun t ↦ t i) e)
  have h := Subgroup.card_dvd_of_injective f inj
  rw [Nat.card_perm, Nat.card_fin, card_GL_field, ZMod.card] at h
  rwa [← Fin.prod_univ_eq_prod_range (fun k ↦ 2 ^ n - 2 ^ k)]

end Bariz.Turkey.MO1996.P5
