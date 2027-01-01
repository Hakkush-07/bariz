module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Card
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring

/-!
# Turkey Mathematical Olympiad 2002, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h396112p2202300)

## Restatement

Find all primes $p$ for which there are exactly $p$ ordered pairs of
integers $(x,y)$ with $0\le x,y<p$ satisfying
$$y^2\equiv x^3-x\pmod p.$$

## Solution

The answers are $2$ and all primes congruent to $3$ modulo $4$.
For $p=2$ the solutions are $(0,0),(1,0)$.

Let $p$ be odd and put $f(x)=x^3-x$. The three roots $0,1,-1$ give one
solution each. Pair the remaining values of $x$ as $x,-x$, noting that
$f(-x)=-f(x)$.

If $p\equiv3\pmod4$, exactly one member of each pair gives a square,
since $-1$ is a nonsquare. Thus every pair contributes two solutions,
giving $3+2(p-3)/2=p$ in all.

If $p\equiv1\pmod4$, then $-1$ is a square. Each pair contributes either
zero or four solutions, so the total is $3$ modulo $4$ and cannot be $p$.
$\square$
-/

namespace Bariz.Turkey.MO2002.P4

open Finset

variable {p : ℕ} [Fact p.Prime]

public def count (p : ℕ) [NeZero p] : ℕ :=
  #{z : ZMod p × ZMod p | z.2 ^ 2 = z.1 ^ 3 - z.1}

private def f (x : ZMod p) := x ^ 3 - x

private lemma sign (x : ZMod p) : f (-x) = -1 * f x := by unfold f; ring

private lemma total (hp : p ≠ 2) :
    (count p : ℤ) = ∑ x : ZMod p, (quadraticChar (ZMod p) (f x) + 1) := by
  have c : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  unfold count
  rw [← sum_boole, Fintype.sum_prod_type]
  refine sum_congr rfl (fun x _ ↦ ?_)
  rw [sum_boole]
  have eq : {y : ZMod p | y ^ 2 = f x}.toFinset = univ.filter (fun y ↦ y ^ 2 = f x) := by
    ext; simp
  rw [← quadraticChar_card_sqrts c (f x), eq]
  rfl

private lemma good (hp : p ≠ 2) (h : p % 4 = 3) : count p = p := by
  have neg : quadraticChar (ZMod p) (-1) = -1 := by
    rw [quadraticChar_neg_one_iff_not_isSquare, FiniteField.isSquare_neg_one_iff, ZMod.card]
    exact not_not.mpr h
  have e := Fintype.sum_equiv (Equiv.neg (ZMod p))
    (fun x ↦ quadraticChar (ZMod p) (f x)) (fun x ↦ -quadraticChar (ZMod p) (f x))
    (by
      intro x
      change _ = -quadraticChar (ZMod p) (f (-x))
      rw [sign, map_mul, neg, neg_one_mul, neg_neg])
  rw [sum_neg_distrib] at e
  have t := total hp
  rw [sum_add_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one] at t
  omega

private lemma roots (odd : p % 2 = 1) :
    #{x : ZMod p | f x = 0} = 3 := by
  have eq : univ.filter (fun x : ZMod p ↦ f x = 0) = ({0, 1, -1} : Finset (ZMod p)) := by
    ext x
    have fact : f x = x * (x - 1) * (x + 1) := by unfold f; ring
    simp [fact, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg, or_assoc]
  have ne : (1 : ZMod p) ≠ -1 := by
    intro h
    rcases (ZMod.neg_eq_self_iff 1).mp h.symm with z | e
    · exact one_ne_zero z
    · omega
  rw [eq, card_insert_of_notMem (by simp), card_pair ne]

private lemma bad (odd : p % 2 = 1) (h : p % 4 ≠ 3) : count p ≠ p := by
  have pos : quadraticChar (ZMod p) (-1) = 1 := by
    rw [quadraticChar_one_iff_isSquare (by simp), FiniteField.isSquare_neg_one_iff, ZMod.card]
    exact h
  let s := univ.filter (fun x : ZMod p ↦ quadraticChar (ZMod p) (f x) = 1)
  have even : 2 ∣ #s := by
    rw [← ZMod.natCast_eq_zero_iff]
    have sum : ∑ _x ∈ s, (1 : ZMod 2) = 0 := by
      refine sum_involution (fun x _ ↦ -x) ?_ ?_ ?_ ?_
      · intros; decide
      · intro x hx _ e
        rcases (ZMod.neg_eq_self_iff x).mp e with rfl | eq
        · have := (mem_filter.mp hx).2
          simp [f] at this
        · omega
      · intro x hx
        exact mem_filter.mpr ⟨mem_univ _, by
          rw [sign, map_mul, pos, one_mul]
          exact (mem_filter.mp hx).2⟩
      · exact fun _ _ ↦ neg_neg _
    simpa using sum
  have t := total (by omega : p ≠ 2)
  have val (x : ZMod p) : quadraticChar (ZMod p) (f x) + 1 =
      (if f x = 0 then 1 else 0) +
        2 * (if quadraticChar (ZMod p) (f x) = 1 then 1 else 0) := by
    by_cases z : f x = 0
    · simp [z]
    rcases quadraticChar_dichotomy z with u | u <;> simp [z, u]
  simp_rw [val] at t
  rw [sum_add_distrib, ← mul_sum, sum_boole, sum_boole, roots odd] at t
  change (count p : ℤ) = 3 + 2 * ↑(#s) at t
  omega

public theorem solution (p : ℕ) [Fact p.Prime] :
    count p = p ↔ p = 2 ∨ p % 4 = 3 := by
  by_cases hp : p = 2
  · subst p
    exact iff_of_true (by decide +kernel : count 2 = 2) (.inl rfl)
  have odd := (Fact.out : p.Prime).eq_two_or_odd.resolve_left hp
  by_cases h : p % 4 = 3
  · exact iff_of_true (good hp h) (.inr h)
  exact iff_of_false (bad odd h) (not_or.mpr ⟨hp, h⟩)

end Bariz.Turkey.MO2002.P4
