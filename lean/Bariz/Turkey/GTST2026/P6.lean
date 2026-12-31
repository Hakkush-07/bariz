module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey EGMO Team Selection Test 2026, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3765170p37136478)

## Restatement

Find all polynomials $P$ with integer coefficients such that
$\gcd(n+P(m),mP(n))=1$ for every pair of coprime positive integers $m,n$.

## Solution

**Answer.** $P(X)=\pm X^k$, where $k$ is a positive integer.

Put $a=P(0)$ and take $m=1+a^2$, $n=m-a$. These are positive and coprime.
Since $m$ divides $P(m)-a$, both arguments of the gcd are divisible by $m$.
Thus $m=1$ and $a=0$. The zero polynomial fails for $m=1,n=2$.

Write $P=X^kQ$ with $k>0$ and $c=Q(0)\ne0$. For every $m>1$ coprime to $c$,
the congruence $Q(m)\equiv c\pmod m$ shows that $Q(m)$ is nonzero and
coprime to $m$. Take $n=|Q(m)|$. Then $n$ divides $P(m)$ and, since $P(0)=0$,
also $P(n)$. Hence $n=1$. This gives $Q(m)^2=1$ for infinitely many $m$,
so $Q^2=1$ identically.

Conversely, for $P=\pm X^k$ with $k>0$, the number $n+P(m)$ is coprime to
both $m$ and $n$, so it is coprime to $mP(n)$. $\square$
-/

open Polynomial

namespace Bariz.Turkey.GTST2026.P6

variable {P Q : ℤ[X]} {m : ℤ} {k : ℕ}

@[expose] public def Valid (P : ℤ[X]) : Prop :=
  ∀ m n : ℤ, 0 < m → 0 < n → Int.gcd m n = 1 →
    Int.gcd (n + P.eval m) (m * P.eval n) = 1

lemma condition (h : Valid P) {n : ℤ} (hm : 0 < m) (hn : 0 < n) (cop : IsCoprime m n) :
    IsCoprime (n + P.eval m) (m * P.eval n) :=
  Int.isCoprime_iff_gcd_eq_one.mpr (h m n hm hn (Int.isCoprime_iff_gcd_eq_one.mp cop))

lemma difference (P : ℤ[X]) (m : ℤ) : m ∣ P.eval m - P.eval 0 := by
  simpa only [sub_zero] using sub_dvd_eval_sub m 0 P

/-- If c is the constant coefficient, use m = 1 + c² and n = m - c.
Then m divides both arguments of the gcd. -/
lemma constant_zero (h : Valid P) : P.eval 0 = 0 := by
  let c := P.eval 0
  let m := 1 + c ^ 2
  have hm : 0 < m := by unfold m; positivity
  have hn : 0 < m - c := by unfold m; nlinarith [sq_nonneg (2 * c - 1)]
  have cop : IsCoprime m (m - c) := ⟨1 - c, c, by unfold m; ring⟩
  have dvd : m ∣ m - c + P.eval m := by
    rw [show m - c + P.eval m = m + (P.eval m - c) by ring]
    exact dvd_add (dvd_refl _) (difference P m)
  have unit := (condition h hm hn cop).isUnit_of_dvd' dvd (dvd_mul_right m _)
  have eq : m = 1 := (Int.isUnit_iff.mp unit).resolve_right (by omega)
  change c = 0
  unfold m at eq
  nlinarith

lemma nonzero (h : Valid P) : P ≠ 0 := by
  rintro rfl
  have eq := h 1 2 (by decide) (by decide) (by decide)
  simp only [eval_zero, add_zero, mul_zero] at eq
  exact absurd eq (by decide)

/-- A divisor of P(m) coprime to m has to be a unit. -/
lemma unit_divisor (h : Valid P) (hm : 1 < m) {d : ℤ} (cop : IsCoprime m d)
    (dvd : d ∣ P.eval m) : IsUnit d := by
  have ne : d ≠ 0 := by
    rintro rfl
    rw [isCoprime_zero_right, Int.isUnit_iff] at cop
    omega
  have test := condition h (by omega : 0 < m) (abs_pos.mpr ne) cop.abs_right
  have hd : d ∣ |d| := (dvd_abs _ _).mpr (dvd_refl d)
  have hn : |d| ∣ P.eval |d| := by
    simpa only [constant_zero h, sub_zero] using difference P |d|
  exact test.isUnit_of_dvd' (dvd_add hd dvd) (dvd_mul_of_dvd_right (hd.trans hn) m)

/-- Remove all powers of X. For m coprime to the remaining constant
coefficient, Q(m) is coprime to m too. -/
lemma unit_value (h : Valid P) (factor : P = X ^ k * Q) (hm : 1 < m)
    (cop : IsCoprime m (Q.eval 0)) : IsUnit (Q.eval m) := by
  obtain ⟨a, ha⟩ := difference Q m
  have eval : Q.eval m = Q.eval 0 + m * a := by linarith
  apply unit_divisor h hm (eval.symm ▸ cop.add_mul_left_right a)
  rw [factor, eval_mul]
  exact dvd_mul_left _ _

/-- On the progression m = 1 + c²(j+1) the polynomial Q² agrees
with the constant polynomial 1. -/
lemma remaining_factor (h : Valid P) (factor : P = X ^ k * Q) (nonzero : Q.eval 0 ≠ 0) :
    Q = 1 ∨ Q = -1 := by
  let c := Q.eval 0
  let f (j : ℕ) : ℤ := 1 + c ^ 2 * (j + 1)
  have pos : 0 < c ^ 2 := sq_pos_of_ne_zero nonzero
  have inj : Function.Injective f := by
    intro i j eq
    have e := mul_left_cancel₀ pos.ne' (add_left_cancel eq)
    exact Nat.cast_injective (add_right_cancel e)
  apply sq_eq_one_iff.mp
  apply eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective inj).mono ?_
  rintro _ ⟨j, rfl⟩
  have large : 1 < f j := by
    unfold f
    exact lt_add_of_pos_right _ (by positivity)
  have cop : IsCoprime (f j) c := ⟨1, -c * (j + 1), by unfold f; ring⟩
  have unit := unit_value h factor large cop
  change eval (f j) (Q ^ 2) = eval (f j) 1
  rw [eval_pow, eval_one, sq_eq_one_iff]
  exact Int.isUnit_iff.mp unit

lemma necessary (h : Valid P) : ∃ k : ℕ, 0 < k ∧ (P = X ^ k ∨ P = -(X ^ k)) := by
  have hp := nonzero h
  obtain ⟨Q, factor, last⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp 0
  rw [map_zero, sub_zero] at factor last
  rw [X_dvd_iff, coeff_zero_eq_eval_zero] at last
  refine ⟨P.rootMultiplicity 0, (rootMultiplicity_pos hp).mpr (constant_zero h), ?_⟩
  rcases remaining_factor h factor last with rfl | rfl
  · exact .inl (by simpa only [mul_one] using factor)
  · exact .inr (by simpa only [mul_neg, mul_one] using factor)

/-- For either sign, n + P(m) is coprime to both m and n. -/
lemma sufficient (hk : 0 < k) (sign : P = X ^ k ∨ P = -(X ^ k)) : Valid P := by
  intro m n _ _ h
  have cop := Int.isCoprime_iff_gcd_eq_one.mpr h
  have dvd : m ∣ P.eval m := by
    rcases sign with rfl | rfl <;> simp [dvd_pow_self m hk.ne']
  obtain ⟨a, ha⟩ := dvd
  have first : IsCoprime (n + P.eval m) m := by
    rw [ha]
    exact cop.symm.add_mul_left_left a
  have aux : IsCoprime (P.eval m) n := by
    rcases sign with rfl | rfl
    · rw [eval_X_pow]
      exact cop.pow_left
    · rw [eval_neg, eval_X_pow]
      exact cop.pow_left.neg_left
  have second : IsCoprime (n + P.eval m) n := by
    simpa only [mul_one] using aux.mul_add_left_left 1
  apply Int.isCoprime_iff_gcd_eq_one.mp
  apply first.mul_right
  rcases sign with rfl | rfl
  · rw [eval_X_pow (x := n)]
    exact second.pow_right
  · rw [eval_neg (x := n), eval_X_pow (x := n)]
    exact second.pow_right.neg_right

public theorem solution (P : ℤ[X]) :
    Valid P ↔ ∃ k : ℕ, 0 < k ∧ (P = X ^ k ∨ P = -(X ^ k)) :=
  ⟨necessary, fun ⟨_, hk, sign⟩ => sufficient hk sign⟩

end Bariz.Turkey.GTST2026.P6
