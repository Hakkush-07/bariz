module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.CharZero.Infinite

/-!
# Turkey Team Selection Test 2019, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1810268p12055712)

## Restatement

Let $P$ be a nonconstant polynomial with real coefficients, all of whose
roots are real. Suppose there is a polynomial $Q$ with real coefficients
such that $P(x)^2=P(Q(x))$ for every real $x$. Prove that all the roots
of $P$ are equal.

## Solution

Comparing degrees gives $\deg Q=2$. Write $Q(x)=ax^2+bx+c$, where $a\ne0$.

Let $S$ be the set of roots of $P$. The equation gives $Q(x)\in S$
if and only if $x\in S$. Moreover, for each $y\in S$, the polynomial
$Q(x)-y$ divides $P(Q(x))=P(x)^2$. Thus it has a real root, necessarily
in $S$. Hence $Q$ maps $S$ onto itself and is therefore injective on $S$.

But $Q(-b/a-x)=Q(x)$. Thus for any $x\in S$ we also have $-b/a-x\in S$,
so $-b/a-x=x$. Hence every root is $-b/(2a)$. $\square$
-/

namespace Bariz.Turkey.TST2019.P5

open Polynomial

variable {P Q : ℝ[X]}

/-- Each root of P has a real preimage under Q. -/
private lemma preimage (hp : 0 < P.natDegree) (split : P.Splits)
    (eq : P ^ 2 = P.comp Q) (deg : Q.natDegree = 2) {y : ℝ} (hy : P.IsRoot y) :
    ∃ x, Q.eval x = y := by
  have dvd : Q - C y ∣ P ^ 2 := by
    obtain ⟨R, hR⟩ := dvd_iff_isRoot.mpr hy
    refine ⟨R.comp Q, ?_⟩
    rw [eq, hR, mul_comp, sub_comp, X_comp, C_comp]
  have splits := (split.pow 2).of_dvd (pow_ne_zero 2 (ne_zero_of_natDegree_gt hp)) dvd
  have pos : 0 < (Q - C y).natDegree := by rw [natDegree_sub_C, deg]; decide
  obtain ⟨x, hx⟩ := splits.exists_eval_eq_zero (natDegree_pos_iff_degree_pos.mp pos).ne'
  rw [eval_sub, eval_C] at hx
  exact ⟨x, sub_eq_zero.mp hx⟩

/-- Symmetry of the quadratic about its axis. -/
private lemma reflection (deg : Q.natDegree = 2) (x : ℝ) :
    Q.eval (-Q.coeff 1 / Q.coeff 2 - x) = Q.eval x := by
  let u := -Q.coeff 1 / Q.coeff 2
  have nz : Q.coeff 2 ≠ 0 := by
    rw [← deg, coeff_natDegree, leadingCoeff_ne_zero]
    exact ne_zero_of_natDegree_gt (show 0 < Q.natDegree by omega)
  have h : u * Q.coeff 2 = -Q.coeff 1 := div_mul_cancel₀ _ nz
  have form (t : ℝ) : Q.eval t = Q.coeff 0 + Q.coeff 1 * t + Q.coeff 2 * t ^ 2 := by
    rw [eval_eq_sum_range, deg]
    simp [Finset.sum_range_succ]
  change Q.eval (u - x) = Q.eval x
  rw [form, form]
  linarith [congrArg (fun a : ℝ => a * (u - 2 * x)) h]

public theorem solution (hp : 0 < P.natDegree) (split : P.Splits)
    (h : ∀ x : ℝ, P.eval x ^ 2 = P.eval (Q.eval x)) :
    ∀ x y : ℝ, P.IsRoot x → P.IsRoot y → x = y := by
  have eq : P ^ 2 = P.comp Q := Polynomial.funext fun x => by
    rw [eval_pow, eval_comp, h]
  have deg : Q.natDegree = 2 := by
    have d := congrArg natDegree eq
    rw [natDegree_pow, natDegree_comp, mul_comm] at d
    exact Nat.eq_of_mul_eq_mul_left hp d.symm
  let S := P.roots.toFinset
  have mem (x : ℝ) : x ∈ S ↔ P.IsRoot x :=
    Multiset.mem_toFinset.trans (mem_roots (ne_zero_of_natDegree_gt hp))
  have closed (x : ℝ) : Q.eval x ∈ S ↔ x ∈ S := by
    rw [mem, mem, IsRoot.def, IsRoot.def, ← h, sq_eq_zero_iff]
  have inj : Set.InjOn (fun x => Q.eval x) S := by
    apply Finset.injOn_of_surjOn_of_card_le (s := S) (t := S) _ _ _ le_rfl
    · exact fun x hx => (closed x).mpr hx
    · intro y hy
      obtain ⟨x, hx⟩ := preimage hp split eq deg ((mem y).mp hy)
      exact ⟨x, (closed x).mp (hx.symm ▸ (show y ∈ S from hy)), hx⟩
  have fixed (x : ℝ) (hx : P.IsRoot x) : -Q.coeff 1 / Q.coeff 2 - x = x := by
    have hx' := (mem x).mpr hx
    apply inj _ hx' (reflection deg x)
    rw [Finset.mem_coe, ← closed, reflection deg]
    exact (closed x).mpr hx'
  intro x y hx hy
  linarith [fixed x hx, fixed y hy]

end Bariz.Turkey.TST2019.P5
