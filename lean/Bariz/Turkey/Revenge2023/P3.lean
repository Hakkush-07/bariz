module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Nat.Digits.Defs

import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# Turkey Olympic Revenge 2023, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3027076p27225696)

## Restatement

Let $s(n)$ be the sum of the decimal digits of $n$.
Find all polynomials $P$ with integer coefficients such that
$$
s(x)=s(y)\implies s(|P(x)|)=s(|P(y)|)
$$
for all nonnegative integers $x,y$.

Proposed by Şevket Onur YILMAZ

## Solution

**Answer.** All constants and $P(x)=\pm(10^tx+c)$ with $t\ge0$ and $0\le c<10^t$.

Assume $P$ is nonconstant of degree $d$, and let $a$ be the absolute value of its
leading coefficient. Fix $C$ such that the sum of the absolute values of the
coefficients is less than $10^C$.

**The leading term.** If $s(x)=9k$, compare $10^u x$ with $10^k-1$. For sufficiently
large $u$ the lower terms of $P(10^u x)$ together have absolute value less than
$10^{ud}$. Thus deleting the last $ud$ digits of $|P(10^u x)|$ leaves either
$ax^d$ or $ax^d-1$. Adding one increases the digit sum by at most one, so
$$
s(ax^d)\le s(|P(10^u x)|)+1=s(|P(10^k-1)|)+1\le 9(C+kd)+1.
$$
The last bound follows from $|P(10^k-1)|<10^{C+kd}$.

**The degree.** Suppose $d\ge2$. Let $m=9j$ for a large positive integer $j$,
and take
$$
A(X)=\sum_{i=0}^{m-1}X^i+\sum_{i=0}^{m-1}X^{mi}.
$$
For a power of ten $B$ larger than every coefficient of both $A$ and $aA^d$,
the coefficients occupy separate blocks of digits upon evaluation at $B$.
Thus $x=A(B)$ has digit sum $2m=18j$, since the coefficients of $A$ are at
most two. Moreover $aA^d$ has a positive coefficient in every degree from $0$
to $m^2-1$. Indeed, each such degree has the form $i+mh$ with $0\le i,h<m$,
and the other $d-2$ factors can contribute their constant terms. Therefore
$$
m^2\le s(ax^d)\le 9(C+2jd)+1,
$$
a contradiction for large $j$.

**The linear case.** Replacing $P$ by $-P$ if necessary, write $P(x)=ax+b$.
Now take $A(X)=1+X+\dots+X^{9k-1}$ and $B$ a power of ten greater than $a$.
Our bound gives $9k\,s(a)\le 9(C+k)+1$ for every $k$, so $s(a)=1$ and $a=10^t$.

If $b<0$, then $10^{t+u}-|b|$ contains arbitrarily many nines as $u$ grows,
whereas $s(|P(10^u)|)$ is constant. Hence $b\ge0$. Comparing $x$ with $10^u x$
for large $u$ gives $s(10^t x+b)=s(x)+s(b)$. Write $b=10^t q+c$ with $0\le c<10^t$.
If $q>0$, take $x=10^v-q>0$. This gives $1+s(c)=s(x)+s(q)+s(c)$, impossible.
Thus $q=0$.

Conversely, the listed polynomials work since appending the last $t$ digits
adds the fixed amount $s(c)$ to the digit sum. $\square$
-/

namespace Bariz.Turkey.Revenge2023.P3

open Polynomial Finset

@[expose] public def s (x : ℕ) : ℕ := (Nat.digits 10 x).sum

@[expose] public def Preserves (P : ℤ[X]) : Prop :=
  ∀ x y : ℕ, s x = s y → s (P.eval (x : ℤ)).natAbs = s (P.eval (y : ℤ)).natAbs

variable {x y k d : ℕ} {P : ℤ[X]}

@[simp] lemma s_zero : s 0 = 0 := by simp [s]

lemma one_digit (hx : x < 10) : s x = x := by
  by_cases hz : x = 0
  · simp [hz]
  simp [s, Nat.digits_of_lt 10 x hz hx]

lemma blocks (hx : x < 10 ^ k) (y : ℕ) : s (x + 10 ^ k * y) = s x + s y := by
  by_cases hy : y = 0
  · simp [hy]
  have le := (Nat.digits_length_le_iff (by decide : 1 < 10) x).mpr hx
  have h := Nat.digits_append_zeroes_append_digits (n := x)
    (k := k - (Nat.digits 10 x).length) (by decide : 1 < 10) (Nat.pos_of_ne_zero hy)
  rw [Nat.add_sub_of_le le] at h
  simp [s, ← h, List.sum_replicate]

@[simp] lemma shift (k x : ℕ) : s (10 ^ k * x) = s x := by
  simpa using blocks (show 0 < 10 ^ k by positivity) x

@[simp] lemma s_pow (k : ℕ) : s (10 ^ k) = 1 := by
  simpa [one_digit (by decide : 1 < 10)] using shift k 1

lemma last_digit (x : ℕ) : s x = x % 10 + s (x / 10) := by
  by_cases h : x = 0
  · simp [h]
  simp [s, Nat.digits_eq_cons_digits_div (by decide : 1 < 10) h]

lemma digit_pos (hx : 0 < x) : 0 < s x := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    rw [last_digit]
    by_cases h : 0 < x / 10
    · exact Nat.add_pos_right _ (ih _ (by omega) h)
    omega

lemma digit_upper (h : x < 10 ^ k) : s x ≤ 9 * k := by
  induction k generalizing x with
  | zero => simp [show x = 0 by simpa using h]
  | succ k ih =>
    rw [pow_succ] at h
    have := ih ((Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).mpr h)
    rw [last_digit]
    omega

lemma nines (k : ℕ) : s (10 ^ k - 1) = 9 * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := Nat.pow_pos (by decide : 0 < 10) (n := k)
    rw [pow_succ, show 10 ^ k * 10 - 1 = 9 + 10 ^ 1 * (10 ^ k - 1) by omega,
      blocks (by decide : 9 < 10 ^ 1), one_digit (by decide : 9 < 10), ih]
    omega

lemma add_one (x : ℕ) : s (x + 1) ≤ s x + 1 := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    rw [last_digit (x + 1), last_digit x]
    by_cases h : x % 10 = 9
    · rw [show (x + 1) / 10 = x / 10 + 1 by omega]
      have := ih (x / 10) (by omega)
      omega
    rw [show (x + 1) / 10 = x / 10 by omega]
    omega

lemma sum_one (h : s x = 1) : ∃ t : ℕ, x = 10 ^ t := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    rw [last_digit] at h
    by_cases hq : 0 < x / 10
    · have := digit_pos hq
      obtain ⟨t, ht⟩ := ih (x / 10) (by omega) (by omega)
      exact ⟨t + 1, by rw [pow_succ]; omega⟩
    rw [show x / 10 = 0 by omega, s_zero] at h
    exact ⟨0, by omega⟩

/-- A perturbation smaller than one block can borrow at most one from the
leading block. -/
lemma leading_block {u v : ℤ} {w : ℕ} (hu : u.natAbs = w * 10 ^ k)
    (hv : v.natAbs < 10 ^ k) : s w ≤ s (v + u).natAbs + 1 := by
  let N := (v + u).natAbs
  have h₁ : N < (w + 1) * 10 ^ k := by
    rw [add_mul, one_mul]
    exact (Int.natAbs_add_le _ _).trans_lt (by omega)
  have h₂ : (w - 1) * 10 ^ k ≤ N := by
    have h := Int.natAbs_sub_le (v + u) v
    rw [add_sub_cancel_left] at h
    rw [Nat.sub_mul, one_mul]
    omega
  have hi := (Nat.div_lt_iff_lt_mul (by positivity)).mpr h₁
  have lo := (Nat.le_div_iff_mul_le (by positivity)).mpr h₂
  have cut : s (N / 10 ^ k) ≤ s N := by
    have hh := blocks (Nat.mod_lt N (by positivity : 0 < 10 ^ k)) (N / 10 ^ k)
    rw [Nat.mod_add_div] at hh
    omega
  change s w ≤ s N + 1
  rcases (show w = N / 10 ^ k ∨ w = N / 10 ^ k + 1 by omega) with he | he
  · rw [he]; omega
  · rw [he]
    exact (add_one _).trans (by omega)


def size (P : ℤ[X]) := ∑ i ∈ range (P.natDegree + 1), (P.coeff i).natAbs

lemma eval_upper (P : ℤ[X]) (h : y < 10 ^ k) :
    s (P.eval (y : ℤ)).natAbs ≤ 9 * (size P + k * P.natDegree) := by
  apply digit_upper
  rw [pow_add, pow_mul, eval_eq_sum_range]
  refine (Int.natAbs_sum_le _ _).trans_lt ?_
  calc
    _ ≤ size P * (10 ^ k) ^ P.natDegree := by
      rw [size, sum_mul]
      apply sum_le_sum
      intro i hi
      rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
      have le : i ≤ P.natDegree := Nat.le_of_lt_succ (mem_range.mp hi)
      exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left h.le _).trans
        (Nat.pow_le_pow_right (by positivity) le))
    _ < _ := Nat.mul_lt_mul_of_pos_right (Nat.lt_pow_self (by decide)) (by positivity)

/-- Isolate the leading term by multiplying the argument by a large power of ten. -/
lemma leading_term (P : ℤ[X]) (hd : 0 < P.natDegree) (x : ℕ) :
    ∃ t : ℕ, s (P.leadingCoeff.natAbs * x ^ P.natDegree) ≤
      s (P.eval (↑(10 ^ t * x : ℕ) : ℤ)).natAbs + 1 := by
  let d := P.natDegree
  let t := ∑ i ∈ range d, (P.coeff i).natAbs * x ^ i
  refine ⟨t, ?_⟩
  rw [eval_eq_sum_range, sum_range_succ]
  apply leading_block (k := t * d)
  · rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, mul_pow, pow_mul]
    change (P.coeff d).natAbs * ((10 ^ t) ^ d * x ^ d) =
      (P.coeff d).natAbs * x ^ d * (10 ^ t) ^ d
    ring
  refine (Int.natAbs_sum_le _ _).trans_lt ?_
  calc
    _ ≤ t * (10 ^ t) ^ (d - 1) := by
      conv_rhs => lhs; unfold t
      rw [sum_mul]
      apply sum_le_sum
      intro i hi
      rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, mul_pow, mul_comm (_ ^ i),
        ← mul_assoc]
      have hi' : i < d := mem_range.mp hi
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by positivity) (by omega))
    _ < 10 ^ t * (10 ^ t) ^ (d - 1) :=
      Nat.mul_lt_mul_of_pos_right (Nat.lt_pow_self (by decide)) (by positivity)
    _ = 10 ^ (t * d) := by rw [← pow_succ', Nat.sub_add_cancel hd, pow_mul]

lemma test_bound (h : Preserves P) (hd : 0 < P.natDegree) (hx : s x = 9 * k) :
    s (P.leadingCoeff.natAbs * x ^ P.natDegree) ≤ 9 * (size P + k * P.natDegree) + 1 := by
  obtain ⟨t, ht⟩ := leading_term P hd x
  have he := h (10 ^ t * x) (10 ^ k - 1) (by rw [shift, hx, nines])
  rw [he] at ht
  exact ht.trans (Nat.add_le_add_right (eval_upper P (Nat.sub_lt (by positivity) (by decide))) _)

/-- Evaluating at a sufficiently large power of ten puts each coefficient in a
separate block of digits. -/
lemma sum_blocks (f : ℕ → ℕ) (n t : ℕ) (h : ∀ i < n, f i < 10 ^ t) :
    s (∑ i ∈ range n, f i * (10 ^ t) ^ i) = ∑ i ∈ range n, s (f i) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ', sum_range_succ', pow_zero, mul_one, add_comm _ (f 0)]
    have split : (∑ i ∈ range n, f (i + 1) * (10 ^ t) ^ (i + 1)) =
        10 ^ t * ∑ i ∈ range n, f (i + 1) * (10 ^ t) ^ i := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      rw [pow_succ]
      ring
    rw [split, blocks (h 0 (by omega)), add_comm _ (s (f 0))]
    exact congrArg (s (f 0) + ·) (ih (fun i => f (i + 1)) (fun i hi => h _ (by omega)))

def weight (A : ℕ[X]) := ∑ i ∈ range (A.natDegree + 1), s (A.coeff i)

lemma weight_at (A : ℕ[X]) (ht : A.eval 1 < 10 ^ k) :
    s (A.eval (10 ^ k)) = weight A := by
  rw [eval_eq_sum_range]
  apply sum_blocks
  intro i hi
  rw [eval_eq_sum_range] at ht
  simp only [one_pow, mul_one] at ht
  exact (single_le_sum (f := A.coeff) (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)).trans_lt ht

lemma polynomial_test (h : Preserves P) (hd : 0 < P.natDegree)
    (A : ℕ[X]) (hw : weight A = 9 * k) :
    weight (C P.leadingCoeff.natAbs * A ^ P.natDegree) ≤
      9 * (size P + k * P.natDegree) + 1 := by
  let B := C P.leadingCoeff.natAbs * A ^ P.natDegree
  let t := A.eval 1 + B.eval 1
  have ht : t < 10 ^ t := Nat.lt_pow_self (by decide)
  have h₁ := weight_at (k := t) A (by omega)
  have h₂ := weight_at (k := t) B (by omega)
  change weight B ≤ _
  rw [← h₂]
  unfold B
  rw [eval_mul, eval_C, eval_pow]
  exact test_bound h hd (h₁.trans hw)


lemma weight_lower (A : ℕ[X]) (m n : ℕ) (hn : 0 < n)
    (h : ∀ i < m, n ≤ s (A.coeff i)) : m * n ≤ weight A := by
  have hi : m ≤ A.natDegree + 1 := by
    by_contra! hlt
    have := h _ hlt
    rw [coeff_eq_zero_of_natDegree_lt (by omega), s_zero] at this
    omega
  calc
    m * n = ∑ _i ∈ range m, n := by simp
    _ ≤ ∑ i ∈ range m, s (A.coeff i) := sum_le_sum fun i hi' => h i (mem_range.mp hi')
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono hi) (by intros; exact Nat.zero_le _)

lemma small_coefficients (A : ℕ[X]) (h : ∀ i, A.coeff i < 10) : weight A = A.eval 1 := by
  rw [weight, eval_eq_sum_range]
  exact sum_congr rfl fun i _ => by simp [one_digit (h i)]

noncomputable def flat (m : ℕ) : ℕ[X] := ∑ i ∈ range m, X ^ i

noncomputable def grid (m : ℕ) : ℕ[X] := flat m + ∑ i ∈ range m, X ^ (m * i)

lemma flat_coeff (m i : ℕ) : (flat m).coeff i = if i < m then 1 else 0 := by
  simp [flat, coeff_X_pow]

lemma spaced_coeff {m : ℕ} (hm : 0 < m) (i : ℕ) :
    (∑ j ∈ range m, (X : ℕ[X]) ^ (m * j)).coeff i ≤ 1 := by
  rw [finsetSum_coeff]
  by_cases he : ∃ j ∈ range m, i = m * j
  · obtain ⟨j, hj, rfl⟩ := he
    simp [coeff_X_pow, hm.ne', hj]
  push Not at he
  rw [sum_eq_zero (fun j hj => by simp [coeff_X_pow, he j hj])]
  decide

lemma grid_weight {m : ℕ} (hm : 0 < m) : weight (grid m) = 2 * m := by
  rw [small_coefficients]
  · simp [grid, flat, eval_finsetSum, two_mul]
  intro i
  rw [grid, coeff_add, flat_coeff]
  have := spaced_coeff hm i
  split <;> omega

lemma product_coeff {A B : ℕ[X]} {i j : ℕ}
    (ha : 0 < A.coeff i) (hb : 0 < B.coeff j) :
    0 < (A * B).coeff (i + j) := by
  rw [coeff_mul]
  exact (Nat.mul_pos ha hb).trans_le
    (single_le_sum (f := fun u : ℕ × ℕ => A.coeff u.1 * B.coeff u.2)
      (fun _ _ => Nat.zero_le _) (show (i, j) ∈ antidiagonal (i + j) by simp))

lemma grid_positive {m : ℕ} (hm : 0 < m) (hd : 2 ≤ d) (i : ℕ) (hi : i < m * m) :
    0 < ((grid m) ^ d).coeff i := by
  have first (j : ℕ) (hj : j < m) : 0 < (grid m).coeff j := by
    rw [grid, coeff_add, flat_coeff, ite_eq_left hj]
    omega
  have second (j : ℕ) (hj : j < m) : 0 < (grid m).coeff (m * j) := by
    rw [grid, coeff_add, finsetSum_coeff]
    apply Nat.add_pos_right
    refine lt_of_lt_of_le ?_ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr hj))
    simp
  induction d, hd using Nat.le_induction with
  | base =>
    have h := product_coeff (first _ (Nat.mod_lt i hm))
      (second _ ((Nat.div_lt_iff_lt_mul hm).mpr hi))
    rwa [Nat.mod_add_div, ← sq] at h
  | succ d _ ih =>
    rw [pow_succ]
    exact product_coeff ih (first 0 hm)

/-- Two short progressions of exponents give a full square of nonzero blocks. -/
lemma degree_bound (h : Preserves P) : P.natDegree ≤ 1 := by
  by_contra! hdeg
  have ha : 0 < P.leadingCoeff.natAbs := by
    apply Int.natAbs_pos.mpr
    exact leadingCoeff_ne_zero.mpr fun hz => by simp [hz] at hdeg
  let j := size P + P.natDegree + 1
  let m := 9 * j
  have hm : 0 < m := by unfold m j; omega
  have ub := polynomial_test (k := 2 * j) h (by omega) (grid m)
    (by rw [grid_weight hm]; unfold m; ring)
  have lb := weight_lower (C P.leadingCoeff.natAbs * grid m ^ P.natDegree)
    (m * m) 1 (by decide) (fun i hi => by
      rw [coeff_C_mul]
      exact digit_pos (Nat.mul_pos ha (grid_positive hm hdeg i hi)))
  have bad := lb.trans ub
  unfold m j at bad
  nlinarith [Nat.zero_le (size P * P.natDegree)]

lemma leading_power (h : Preserves P) (hd : P.natDegree = 1) :
    ∃ t : ℕ, P.leadingCoeff.natAbs = 10 ^ t := by
  have ha : 0 < P.leadingCoeff.natAbs := by
    apply Int.natAbs_pos.mpr
    exact leadingCoeff_ne_zero.mpr fun hz => by simp [hz] at hd
  let k := size P + 1
  have hw : weight (flat (9 * k)) = 9 * k := by
    rw [small_coefficients]
    · simp [flat, eval_finsetSum]
    intro i
    rw [flat_coeff]
    split <;> decide
  have ub := polynomial_test h (by omega) _ hw
  rw [hd, pow_one, mul_one] at ub
  have pos := digit_pos ha
  have lb := weight_lower (C P.leadingCoeff.natAbs * flat (9 * k))
    (9 * k) _ pos (fun i hi => by rw [coeff_C_mul, flat_coeff, ite_eq_left hi, mul_one])
  apply sum_one
  by_contra he
  have := (Nat.mul_le_mul_left (9 * k) (show 2 ≤ s P.leadingCoeff.natAbs by omega)).trans
    (lb.trans ub)
  unfold k at this
  omega


lemma negate (h : Preserves P) : Preserves (-P) := by
  intro x y hxy
  simpa only [eval_neg, Int.natAbs_neg] using h x y hxy

lemma constant_nonneg {t : ℕ} {b : ℤ}
    (h : Preserves (C ((10 : ℤ) ^ t) * X + C b)) : 0 ≤ b := by
  by_contra! hb
  let K := s (((10 : ℤ) ^ t + b).natAbs) + 1
  let u := b.natAbs + K
  have he := h (10 ^ u) 1 (by rw [s_pow, one_digit (by decide : 1 < 10)])
  simp only [eval_add, eval_mul, eval_C, eval_X, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
    mul_one] at he
  have gt : b.natAbs < 10 ^ b.natAbs := Nat.lt_pow_self (by decide)
  have repr : ((10 : ℤ) ^ t * 10 ^ u + b).natAbs =
      (10 ^ b.natAbs - b.natAbs) + 10 ^ b.natAbs * (10 ^ (t + K) - 1) := by
    have hpow : (10 : ℤ) ^ t * 10 ^ u = ↑(10 ^ b.natAbs * 10 ^ (t + K) : ℕ) := by
      push_cast
      rw [← pow_add, ← pow_add]
      congr 1
      unfold u
      omega
    rw [hpow, Nat.mul_sub_left_distrib, mul_one]
    have := Nat.le_mul_of_pos_right (10 ^ b.natAbs) (by positivity : 0 < 10 ^ (t + K))
    omega
  rw [repr, blocks (Nat.sub_lt (by positivity) (by omega)), nines] at he
  unfold K at he
  omega

lemma linear_eval {t c : ℕ} (z : ℕ) : ((C ((10 : ℤ) ^ t) * X + C (c : ℤ)).eval (z : ℤ)).natAbs =
    c + 10 ^ t * z := by
  simp only [eval_add, eval_mul, eval_C, eval_X]
  rw [add_comm, ← Nat.cast_ofNat (R := ℤ) (n := 10), ← Nat.cast_pow, ← Nat.cast_mul,
    ← Nat.cast_add, Int.natAbs_natCast]

lemma constant_small {t c : ℕ} (h : Preserves (C ((10 : ℤ) ^ t) * X + C (c : ℤ))) :
    c < 10 ^ t := by
  have add (x : ℕ) : s (c + 10 ^ t * x) = s c + s x := by
    have he := h x (10 ^ c * x) (shift _ _).symm
    have bound : c < 10 ^ (t + c) :=
      (Nat.lt_pow_self (by decide)).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    rwa [linear_eval, linear_eval, ← mul_assoc, ← pow_add, blocks bound] at he
  by_contra! hle
  let q := c / 10 ^ t
  let r := c % 10 ^ t
  have hq : 0 < q := Nat.div_pos hle (by positivity)
  have hr : r < 10 ^ t := Nat.mod_lt _ (by positivity)
  have dec : r + 10 ^ t * q = c := Nat.mod_add_div _ _
  have eq : s c = s r + s q := dec ▸ blocks hr q
  let x := 10 ^ q - q
  have hx : 0 < x := Nat.sub_pos_of_lt (Nat.lt_pow_self (by decide))
  have he : c + 10 ^ t * x = r + 10 ^ t * 10 ^ q := by
    rw [← dec, add_assoc, ← mul_add, show q + x = 10 ^ q by omega]
  have hi := add x
  rw [he, blocks hr, s_pow, eq] at hi
  have := digit_pos hq
  have := digit_pos hx
  omega

lemma linear_case {t : ℕ} {b : ℤ} (h : Preserves (C ((10 : ℤ) ^ t) * X + C b)) :
    ∃ c : ℕ, c < 10 ^ t ∧ b = c := by
  obtain ⟨c, rfl⟩ := Int.eq_ofNat_of_zero_le (constant_nonneg h)
  exact ⟨c, constant_small h, rfl⟩

lemma appended_digits {t c : ℕ} (h : c < 10 ^ t) :
    Preserves (C ((10 : ℤ) ^ t) * X + C (c : ℤ)) := by
  intro x y he
  rw [linear_eval, linear_eval, blocks h, blocks h, he]

public theorem solution (P : ℤ[X]) :
    Preserves P ↔ (∃ b : ℤ, P = C b) ∨
      ∃ t c : ℕ, c < 10 ^ t ∧
        (P = C ((10 : ℤ) ^ t) * X + C (c : ℤ) ∨ P = -(C ((10 : ℤ) ^ t) * X + C (c : ℤ))) := by
  constructor
  · intro h
    by_cases hz : P.natDegree = 0
    · exact Or.inl ⟨_, eq_C_of_natDegree_eq_zero hz⟩
    right
    have hle := degree_bound h
    have hd : P.natDegree = 1 := by omega
    obtain ⟨t, ht⟩ := leading_power h hd
    have hl : P.leadingCoeff = P.coeff 1 := by rw [leadingCoeff, hd]
    rw [hl] at ht
    have cases : P.coeff 1 = (10 : ℤ) ^ t ∨ P.coeff 1 = -(10 : ℤ) ^ t := by
      have h' : (↑(10 ^ t : ℕ) : ℤ) = (10 : ℤ) ^ t := by push_cast; rfl
      omega
    have eq := eq_X_add_C_of_natDegree_le_one hle
    rcases cases with ha | ha
    · rw [ha] at eq
      rw [eq] at h
      obtain ⟨c, hc, he⟩ := linear_case h
      exact ⟨t, c, hc, Or.inl (by rw [eq, he])⟩
    · have neg : -P = C ((10 : ℤ) ^ t) * X + C (-(P.coeff 0)) := by
        rw [ha] at eq
        conv_lhs => rw [eq]
        simp [add_comm]
      have hn := negate h
      rw [neg] at hn
      obtain ⟨c, hc, he⟩ := linear_case hn
      rw [he] at neg
      exact ⟨t, c, hc, Or.inr (neg_eq_iff_eq_neg.mp neg)⟩
  · rintro (⟨b, rfl⟩ | ⟨t, c, hc, rfl | rfl⟩)
    · intro x y _
      simp
    · exact appended_digits hc
    · exact negate (appended_digits hc)

end Bariz.Turkey.Revenge2023.P3
