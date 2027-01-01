module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Logic.Function.Iterate
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Turkey Team Selection Test 1997, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h448853p2526237)

## Restatement

Let $a_1=\alpha$, $b_1=\beta$ and
$$
a_{n+1}=\alpha a_n-\beta b_n,\qquad b_{n+1}=\beta a_n+\alpha b_n
$$
for all positive integers $n$. How many real pairs $(\alpha,\beta)$ satisfy
$a_{1997}=b_1$ and $b_{1997}=a_1$?

## Solution

Set $z=\alpha+i\beta$. The recurrence gives $a_n+ib_n=z^n$, so the
condition is $z^{1997}=i\bar z$. Clearly $z=0$ works. For $z\ne0$,
taking absolute values gives $|z|^{1996}=1$, hence $|z|=1$. Multiplying
the equation by $z$ now gives $z^{1998}=i$. Conversely, every solution of
this last equation has modulus one and so satisfies the original equation.
There are $1998$ distinct complex solutions of $z^{1998}=i$. Including
zero, there are therefore $1999$ pairs. $\square$
-/

namespace Bariz.Turkey.TST1997.P2

open Complex Polynomial
open scoped ComplexConjugate

@[expose] public noncomputable def step (p q : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * q.1 - p.2 * q.2, p.2 * q.1 + p.1 * q.2)

private lemma terms (z : ℂ) (n : ℕ) :
    (step (equivRealProd z))^[n] (equivRealProd z) = equivRealProd (z ^ (n + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ' z (n + 1)]
    simp [step, add_comm]

private lemma classify (z : ℂ) (n : ℕ) (hn : 0 < n) :
    z ^ (n + 1) = I * conj z ↔ z = 0 ∨ z ^ (n + 2) = I := by
  have unit (h : ‖z‖ = 1) : I * conj z * z = I := by
    rw [mul_assoc, mul_comm (conj z), Complex.mul_conj, normSq_eq_norm_sq, h]
    simp
  constructor
  · intro e
    by_cases hz : z = 0
    · exact Or.inl hz
    have norm : ‖z‖ ^ n * ‖z‖ = 1 * ‖z‖ := by
      simpa only [norm_pow, pow_succ, norm_mul, norm_I, norm_conj] using congrArg norm e
    have u := (pow_eq_one_iff_of_nonneg (norm_nonneg z) hn.ne').mp
      (mul_right_cancel₀ (norm_ne_zero_iff.mpr hz) norm)
    exact Or.inr (by rw [pow_succ z (n + 1), e, unit u])
  · rintro (rfl | e)
    · simp
    have u : ‖z‖ = 1 := by
      apply (pow_eq_one_iff_of_nonneg (norm_nonneg z) (Nat.succ_ne_zero (n + 1))).mp
      rw [← norm_pow, e, norm_I]
    have hz := norm_ne_zero_iff.mp (show ‖z‖ ≠ 0 by rw [u]; exact one_ne_zero)
    exact mul_right_cancel₀ hz (by rw [← pow_succ, e, unit u])

private lemma number (n : ℕ) (hn : 0 < n) :
    {z : ℂ | z = 0 ∨ z ^ n = I}.ncard = n + 1 := by
  classical
  have prim := Complex.isPrimitiveRoot_exp n hn.ne'
  have roots : (nthRootsFinset n I).card = n := by
    rw [nthRootsFinset, ← Multiset.toFinset_eq (prim.nthRoots_nodup I_ne_zero),
      Finset.card_mk, prim.card_nthRoots, ite_eq_left ⟨_, cpow_nat_inv_pow I hn.ne'⟩]
  have eq : {z : ℂ | z = 0 ∨ z ^ n = I} = insert 0 (nthRootsFinset n I : Set ℂ) := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Finset.mem_coe, mem_nthRootsFinset hn]
  have nz : (0 : ℂ) ∉ (nthRootsFinset n I : Set ℂ) := by
    rw [Finset.mem_coe, mem_nthRootsFinset hn, zero_pow hn.ne']
    exact I_ne_zero.symm
  rw [eq, Set.ncard_insert_of_notMem nz, Set.ncard_coe_finset, roots]

private lemma count (n : ℕ) (hn : 0 < n) :
    {p : ℝ × ℝ | (step p)^[n] p = (p.2, p.1)}.ncard = n + 2 + 1 := by
  have eq : {p : ℝ × ℝ | (step p)^[n] p = (p.2, p.1)} =
      equivRealProd '' {z : ℂ | z = 0 ∨ z ^ (n + 2) = I} := by
    ext p
    obtain ⟨z, rfl⟩ := equivRealProd.surjective p
    have swap : ((equivRealProd z).2, (equivRealProd z).1) = equivRealProd (I * conj z) := by
      simp
    rw [equivRealProd.injective.mem_set_image, Set.mem_ofPred_eq,
      terms, swap, equivRealProd.apply_eq_iff_eq, classify z n hn]
    rfl
  rw [eq, equivRealProd.injective.injOn.ncard_image, number _ (by omega)]

public theorem solution :
    {p : ℝ × ℝ | (step p)^[1996] p = (p.2, p.1)}.ncard = 1999 :=
  count 1996 (by decide)

end Bariz.Turkey.TST1997.P2
