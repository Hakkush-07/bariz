module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2016, Problem 9

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1225651p6159696)

## Restatement

For a prime $p$, let $K_p$ consist of the polynomials of degree less than $p$
with coefficients in $\{0,1,\ldots,p-1\}$. Determine all primes $p$ for which
any two polynomials $P,Q\in K_p$ satisfying
$$
P(Q(n))\equiv n\pmod p
$$
for every integer $n$ have the same degree.

## Solution

**Answer.** $2,3,5,7$.

Put $m=p-1$. Let $a,b$ be relatively prime to $m$ with $ab\equiv1\pmod m$,
and let $i,j$ be their representatives in $\{1,\ldots,m\}$. By Fermat's
little theorem $x^{ij}=x$ in $\mathbb F_p$, including at $x=0$. Thus the
polynomials $X^i,X^j$ must have $i=j$. In particular,
$$
a^2\equiv1\pmod m\qquad\text{whenever }\gcd(a,m)=1.
$$

If $3\nmid m$, taking $a=3$ gives $m\mid8$. Otherwise write $m=3t$.
If $3\mid t$, taking $a=t+1$ gives $3t\mid t(t+2)$, a contradiction.
Thus $3\nmid t$, and taking $a=t+3$ gives $t\mid8$. Hence $m\mid24$,
leaving $p=2,3,5,7,13$. The last one fails. Indeed, take
$$
P(X)=X^5+5X^3+5X,\qquad Q(X)=12X^9+4X^7+6X.
$$
Direct substitution gives $P(Q(x))=x$ for $x=0,1,\ldots,6$ modulo $13$,
and both polynomials are odd.

We now work in $\mathbb F_p$ for $p=2,3,5,7$. The functions $P,Q$ are
inverse permutations. For a polynomial $R$ of degree at most $m$,
$$
\sum_{x\in\mathbb F_p}R(x)=-[X^m]R(X).
$$
Indeed, the sum of $x^m$ is $-1$. For $0<i<m$, the polynomial $X^i-1$
has at most $i$ roots, so we can choose $c\ne0$ with $c^i\ne1$.
Replacing $x$ by $cx$ shows that the sum of $x^i$ vanishes. The constant
term also sums to zero.

Neither degree can be a divisor $d>1$ of $m$. Otherwise, raising the
corresponding polynomial to the power $m/d$ gives a polynomial of degree
$m$ whose values sum to $\sum_x x^{m/d}=0$. Thus the only possible degrees
are $1$ for $p=2,3$, $1,3$ for $p=5$, and $1,4,5$ for $p=7$.

Suppose $d=\deg P>e=\deg Q$, interchanging $P,Q$ if necessary. Set $k=m-d$.
In every remaining case $ke+1<m$. But substituting $x=Q(y)$ gives
$$
\sum_x x^kP(x)=\sum_y Q(y)^k y.
$$
The left side is nonzero by the degree formula, while the right side is
zero. This contradiction finishes the proof. $\square$

## Formalization

Reducing the coefficients modulo $p$ identifies $K_p$ with the polynomials
over $\mathbb F_p$ of degree less than $p$. This preserves the degree, and
every residue is represented by an integer.
-/

namespace Bariz.Turkey.TST2016.P9

open Polynomial Finset

private def SameDegree (p : ℕ) : Prop :=
  ∀ P Q : (ZMod p)[X], P.natDegree < p → Q.natDegree < p →
    (∀ x : ZMod p, P.eval (Q.eval x) = x) → P.natDegree = Q.natDegree

private lemma representative {a m : ℕ} (ha : 0 < a) (hm : 0 < m) :
    ∃ i, 0 < i ∧ i ≤ m ∧ i ≡ a [MOD m] := by
  refine ⟨(a - 1) % m + 1, Nat.succ_pos _, Nat.mod_lt _ hm, ?_⟩
  simpa only [Nat.sub_add_cancel ha] using (Nat.mod_modEq (a - 1) m).add_right 1

private lemma monomials {p : ℕ} (hp : p.Prime) (h : SameDegree p)
    (a : ℕ) (ha : 0 < a) (co : a.Coprime (p - 1)) : a ^ 2 ≡ 1 [MOD p - 1] := by
  have : Fact p.Prime := ⟨hp⟩
  have hm : 0 < p - 1 := by have := hp.two_le; omega
  let b := a ^ ((p - 1).totient - 1)
  have ab : a * b ≡ 1 [MOD p - 1] := by
    unfold b
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (Nat.totient_pos.mpr hm)]
    exact Nat.ModEq.pow_totient co
  obtain ⟨i, hi, ip, ia⟩ := representative ha hm
  obtain ⟨j, hj, jp, jb⟩ := representative (show 0 < b from pow_pos ha _) hm
  have ij := (ia.mul jb).trans ab
  have eq : ∀ x : ZMod p, eval (eval x (X ^ j)) (X ^ i) = x := by
    intro x
    rw [eval_X_pow, eval_X_pow, ← pow_mul, mul_comm j]
    by_cases hx : x = 0
    · rw [hx, zero_pow (Nat.mul_pos hi hj).ne']
    obtain ⟨r, hr⟩ := (Nat.modEq_iff_dvd' (Nat.mul_pos hi hj)).mp ij.symm
    have e : i * j = (p - 1) * r + 1 := by have := Nat.mul_pos hi hj; omega
    rw [e, pow_succ, pow_mul, ZMod.pow_card_sub_one_eq_one hx, one_pow, one_mul]
  have e := h (X ^ i) (X ^ j) (by rw [natDegree_X_pow]; omega)
    (by rw [natDegree_X_pow]; omega) eq
  rw [natDegree_X_pow, natDegree_X_pow] at e
  rw [pow_two]
  exact (ia.symm.mul ia.symm).trans (by rwa [← e] at ij)

private lemma small_modulus {m : ℕ} (hm : 0 < m)
    (h : ∀ a : ℕ, 0 < a → a.Coprime m → a ^ 2 ≡ 1 [MOD m]) : m ∣ 24 := by
  by_cases three : 3 ∣ m
  · obtain ⟨t, rfl⟩ := three
    have not_three : ¬3 ∣ t := by
      intro dt
      have c : (t + 1).Coprime 3 := by
        apply (Nat.prime_three.coprime_iff_not_dvd.mpr _).symm
        omega
      have co := c.mul_right (show (t + 1).Coprime t by simp)
      have e := (Nat.modEq_iff_dvd' (Nat.one_le_pow 2 _ (Nat.succ_pos t))).mp
        (h _ (Nat.succ_pos _) co).symm
      rw [show (t + 1) ^ 2 - 1 = t * (t + 2) by
        rw [show (t + 1) ^ 2 = t * (t + 2) + 1 by ring, Nat.add_sub_cancel], mul_comm 3] at e
      have := Nat.dvd_of_mul_dvd_mul_left (by omega) e
      omega
    have c := Nat.prime_three.coprime_iff_not_dvd.mpr not_three
    have co := (Nat.coprime_add_self_left.mpr c.symm).mul_right
      (Nat.coprime_self_add_left.mpr c)
    have e := (h _ (by omega) co).of_dvd (Nat.dvd_mul_left t 3)
    have a : t + 3 ≡ 3 [MOD t] := by
      simp
    have d : t ∣ 8 :=
      (Nat.modEq_iff_dvd' (by decide : 1 ≤ 3 ^ 2)).mp ((a.symm.pow 2).trans e).symm
    exact Nat.mul_dvd_mul_left 3 d
  · have e := h 3 (by decide) (Nat.prime_three.coprime_iff_not_dvd.mpr three)
    have d : m ∣ 8 := (Nat.modEq_iff_dvd' (by decide : 1 ≤ 3 ^ 2)).mp e.symm
    exact d.trans (by decide)

private lemma thirteen : ¬SameDegree 13 := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  let P : (ZMod 13)[X] := X ^ 5 + C 5 * X ^ 3 + C 5 * X
  let Q : (ZMod 13)[X] := C 12 * X ^ 9 + C 4 * X ^ 7 + C 6 * X
  have dP : P.natDegree = 5 := by
    unfold P
    rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_add_eq_left_of_natDegree_lt,
      natDegree_X_pow]
    · rw [natDegree_C_mul (by decide), natDegree_X_pow, natDegree_X_pow]
      decide
    · rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_C_mul (by decide),
        natDegree_X, natDegree_X_pow]
      · decide
      · rw [natDegree_C_mul (by decide), natDegree_X_pow, natDegree_X_pow]
        decide
  have dQ : Q.natDegree = 9 := by
    have e : (C 12 * X ^ 9 + C 4 * X ^ 7 : (ZMod 13)[X]).natDegree = 9 := by
      rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_C_mul (by decide), natDegree_X_pow]
      rw [natDegree_C_mul (by decide), natDegree_C_mul (by decide),
        natDegree_X_pow, natDegree_X_pow]
      decide
    unfold Q
    rw [natDegree_add_eq_left_of_natDegree_lt, e]
    rw [e, natDegree_C_mul (by decide), natDegree_X]
    decide
  have eq : ∀ x : ZMod 13, P.eval (Q.eval x) = x := by
    simp only [P, Q, eval_add, eval_mul, eval_C, eval_X, eval_pow]
    decide +kernel
  intro h
  have e := h P Q (by omega) (by omega) eq
  omega

private lemma necessary {p : ℕ} (hp : p.Prime) (h : SameDegree p) :
    p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
  have lo := hp.two_le
  have d := small_modulus (m := p - 1) (by omega) (monomials hp h)
  have hi : p ≤ 25 := by have := Nat.le_of_dvd (by decide) d; omega
  have ne : p ≠ 13 := by rintro rfl; exact thirteen h
  interval_cases p <;> norm_num at *

variable {p : ℕ} [Fact p.Prime]

private lemma top_power :
    (∑ x : ZMod p, x ^ (p - 1)) = -1 := by
  have hp := (Fact.out : Nat.Prime p).two_le
  have eq (x : ZMod p) : x ^ (p - 1) = 1 - if x = 0 then 1 else 0 := by
    by_cases hx : x = 0
    · simp [hx, zero_pow (by omega : p - 1 ≠ 0)]
    · simp [hx, ZMod.pow_card_sub_one_eq_one hx]
  simp_rw [eq]
  rw [sum_sub_distrib]
  simp [ZMod.card]

private lemma sum_eval (R : (ZMod p)[X]) (hr : R.natDegree < p) :
    (∑ x : ZMod p, R.eval x) = -R.coeff (p - 1) := by
  have hp := (Fact.out : Nat.Prime p).two_le
  simp_rw [eval_eq_sum_range' hr]
  rw [sum_comm, show range p = range (p - 1 + 1) by rw [Nat.sub_add_cancel (by omega)],
    sum_range_succ]
  have vanish : ∑ i ∈ range (p - 1), ∑ x : ZMod p, R.coeff i * x ^ i = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [← mul_sum, FiniteField.sum_pow_lt_card_sub_one _ _ (by
      rw [ZMod.card]
      exact mem_range.mp hi), mul_zero]
  rw [vanish, zero_add, ← mul_sum, top_power, mul_neg_one]

private lemma low_degree (R : (ZMod p)[X]) (hr : R.natDegree < p - 1) :
    ∑ x : ZMod p, R.eval x = 0 := by
  rw [sum_eval R (by omega), coeff_eq_zero_of_natDegree_lt hr, neg_zero]

private lemma full_degree (R : (ZMod p)[X]) (hr : R.natDegree = p - 1) :
    ∑ x : ZMod p, R.eval x ≠ 0 := by
  have hp := (Fact.out : Nat.Prime p).two_le
  rw [sum_eval R (by omega), ← hr, coeff_natDegree, neg_ne_zero, leadingCoeff_ne_zero]
  exact ne_zero_of_natDegree_gt (show 0 < R.natDegree by omega)

private lemma permitted_degree (R : (ZMod p)[X]) (hr : R.natDegree < p)
    (bij : Function.Bijective (fun x : ZMod p ↦ R.eval x)) :
    0 < R.natDegree ∧ R.natDegree < p ∧
    ∀ k : ℕ, k < p - 1 → k * R.natDegree ≠ p - 1 := by
  refine ⟨?_, hr, ?_⟩
  · by_contra! hz
    apply zero_ne_one (α := ZMod p)
    apply bij.injective
    change R.eval 0 = R.eval 1
    rw [eq_C_of_natDegree_le_zero hz, eval_C, eval_C]
  intro k hk eq
  apply full_degree (R ^ k) (by rwa [natDegree_pow])
  simp_rw [eval_pow]
  rw [show (∑ x : ZMod p, R.eval x ^ k) = ∑ x : ZMod p, x ^ k from
    (Equiv.ofBijective _ bij).sum_comp (fun x ↦ x ^ k)]
  exact FiniteField.sum_pow_lt_card_sub_one _ k (by rwa [ZMod.card])

private lemma choose_power {p d e : ℕ} (small : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7) (lt : e < d)
    (hd : 0 < d ∧ d < p ∧ ∀ k : ℕ, k < p - 1 → k * d ≠ p - 1)
    (he : 0 < e ∧ e < p ∧ ∀ k : ℕ, k < p - 1 → k * e ≠ p - 1) :
    ∃ k : ℕ, k + d = p - 1 ∧ k * e + 1 < p - 1 := by
  have := hd.2.2 1
  have := hd.2.2 2
  have := hd.2.2 3
  have := he.2.2 2
  have := he.2.2 3
  by_cases h : d = p - 2
  · exact ⟨1, by omega, by omega⟩
  · exact ⟨2, by omega, by omega⟩

private lemma compare_degrees (small : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7)
    (P Q : (ZMod p)[X]) (dp : P.natDegree < p) (dq : Q.natDegree < p)
    (inv : ∀ x : ZMod p, P.eval (Q.eval x) = x)
    (rev : ∀ x : ZMod p, Q.eval (P.eval x) = x) : P.natDegree ≤ Q.natDegree := by
  by_contra! lt
  let e : ZMod p ≃ ZMod p :=
    ⟨(fun x ↦ Q.eval x), (fun x ↦ P.eval x), inv, rev⟩
  have hp := permitted_degree P dp e.symm.bijective
  have hq := permitted_degree Q dq e.bijective
  obtain ⟨k, kp, kq⟩ := choose_power small lt hp hq
  have high : (X ^ k * P).natDegree = p - 1 := by
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) (ne_zero_of_natDegree_gt hp.1),
      natDegree_X_pow, kp]
  have low : (Q ^ k * X).natDegree < p - 1 := by
    apply lt_of_le_of_lt natDegree_mul_le
    rwa [natDegree_pow, natDegree_X]
  apply full_degree _ high
  rw [← low_degree _ low]
  symm
  apply Fintype.sum_equiv e
  intro x
  change eval x (Q ^ k * X) = eval (Q.eval x) (X ^ k * P)
  rw [eval_mul, eval_pow, eval_X, eval_mul, eval_X_pow, inv]

public theorem solution (p : ℕ) (hp : p.Prime) :
    (∀ P Q : (ZMod p)[X], P.natDegree < p → Q.natDegree < p →
      (∀ x : ZMod p, P.eval (Q.eval x) = x) → P.natDegree = Q.natDegree) ↔
    p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨necessary hp, ?_⟩
  intro small P Q dp dq inv
  have left : Function.LeftInverse (fun x ↦ P.eval x) (fun x ↦ Q.eval x) := inv
  have rev : ∀ x : ZMod p, Q.eval (P.eval x) = x := left.rightInverse_of_card_le le_rfl
  exact le_antisymm (compare_degrees small P Q dp dq inv rev)
    (compare_degrees small Q P dq dp rev inv)

end Bariz.Turkey.TST2016.P9
