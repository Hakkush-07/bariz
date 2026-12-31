module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Powerset

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleNumber
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Tactic.FieldSimp

/-!
# Turkey Mathematical Olympiad 2023, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3221909p29483167)

## Restatement

Is there a set of $23$ real numbers having exactly $2422$ nonempty
subsets whose elements have rational product?

## Solution

**Answer.** Yes.

### Solution 1

Let $x=2^{1/2885}$. Take the union of the sets
$$
A=\{x^{2^i}:0\le i\le10\},\qquad B=\{2x^{2^i}:0\le i\le10\},\qquad
C=\{3x^2\}.
$$
These $23$ numbers are distinct, since $x^k$ is rational precisely when
$2885\mid k$. Indeed, if $x^k$ is rational, comparing the exponents of $2$
in $(x^k)^{2885}=2^k$ gives the divisibility.

By binary representation, the subsets of $A$ give each product $x^a$,
$0\le a\le2047$, exactly once. Up to a rational factor, the same is true
for $B$. Thus we need to count triples $(a,b,c)$ with
$$
0\le a,b\le2047,\qquad c\in\{0,2\},\qquad a+b+c=2885,
$$
since the largest possible sum is $4096<2\cdot2885$ and only the empty
subset gives zero. For $c=0$ we may take $838\le a\le2047$, giving $1210$
choices. For $c=2$ we may take $836\le a\le2047$, giving $1212$ choices.
This gives $1210+1212=2422$ subsets. $\square$

### Solution 2

Take a transcendental real number $x$. Consider the $23$ numbers
$x,2x,\ldots,12x$ and
$$
(12+j)x^{-a_j},\qquad
(a_1,\ldots,a_{11})=(7,7,8,10,10,10,10,10,11,12,31).
$$
Since no nonzero integer power of $x$ is rational, the numbers are
distinct. Moreover, a product is rational precisely when the sum of
the exponents is zero.

The first twelve numbers can contribute at most $12$ to this sum. Two
numbers from the second group would contribute at most $-14$, so we must
choose exactly one from that group. For the $j$th choice we need exactly
$a_j$ of the first twelve numbers. Thus the desired count is
$$
2\binom{12}{7}+\binom{12}{8}+5\binom{12}{10}+\binom{12}{11}+\binom{12}{12}
=2422.
$$
The last number belongs to none of the counted subsets. $\square$
-/

namespace Bariz.Turkey.MO2023.P5

open Finset

/-- A rational product is allowed to be any rational number. -/
@[expose] public noncomputable def qualifying (S : Finset ℝ) : Finset (Finset ℝ) := by
  classical
  exact S.powerset.filter fun T => T.Nonempty ∧ ∃ q : ℚ, (q : ℝ) = ∏ t ∈ T, t

/-- Use a Liouville number as a specific transcendental base. -/
lemma base_exists : ∃ x : ℝ, ∀ n : ℤ, n ≠ 0 → Irrational (x ^ n) := by
  let x := liouvilleNumber 2
  have tr : Transcendental ℤ x := by
    simpa only [x, Nat.cast_ofNat] using transcendental_liouvilleNumber (m := 2) (by decide)
  have pos (n : ℕ) (hn : 0 < n) : Irrational (x ^ n) := by
    rw [irrational_iff_ne_rational]
    intro a b _ eq
    apply tr.pow hn
    rw [eq, div_eq_mul_inv]
    exact (isAlgebraic_intCast a).mul (isAlgebraic_intCast b).inv
  refine ⟨x, ?_⟩
  rintro (n | n) ne
  · rw [Int.ofNat_eq_natCast, zpow_natCast]
    exact pos n (Nat.pos_of_ne_zero (fun e => ne (by rw [e]; rfl)))
  · rw [Int.negSucc_eq, zpow_neg, ← Nat.cast_succ, zpow_natCast]
    exact (pos _ (Nat.succ_pos n)).inv

abbrev Index := Fin 12 ⊕ Fin 11

def weight (j : Fin 11) : ℕ :=
  if j.val < 2 then 7 else if j.val = 2 then 8 else if j.val < 8 then 10
  else if j.val = 8 then 11 else if j.val = 9 then 12 else 31

def coefficient : Index → ℕ
  | .inl i => i.val + 1
  | .inr j => j.val + 13

def exponent : Index → ℤ
  | .inl _ => 1
  | .inr j => -(weight j : ℤ)

lemma positive (i : Index) : coefficient i ≠ 0 := by
  cases i <;> simp [coefficient]

noncomputable def value (x : ℝ) (i : Index) := coefficient i * x ^ exponent i

variable {x : ℝ}

/-- If two numbers coincide, a power of x is a quotient of integers. -/
lemma distinct (hx : ∀ n : ℤ, n ≠ 0 → Irrational (x ^ n)) :
    Function.Injective (value x) := by
  have nz : x ≠ 0 := by simpa using (hx 1 one_ne_zero).ne_zero
  intro i j h
  unfold value at h
  have ee : exponent i = exponent j := by
    by_contra ne
    apply (hx _ (sub_ne_zero.mpr ne)).ne_rational (coefficient j) (coefficient i)
    rw [zpow_sub₀ nz]
    push_cast
    have ni : (coefficient i : ℝ) ≠ 0 := by exact_mod_cast positive i
    field_simp
    rw [mul_comm, mul_comm (x ^ exponent j)]
    exact h
  rw [ee] at h
  have eq : coefficient i = coefficient j :=
    Nat.cast_injective (R := ℝ) (mul_right_cancel₀ (zpow_ne_zero _ nz) h)
  cases i <;> cases j <;> simp only [coefficient] at eq <;> simp <;> omega

lemma product (U : Finset Index) (nz : x ≠ 0) :
    ∏ i ∈ U, value x i = (↑(∏ i ∈ U, coefficient i) : ℝ) * x ^ (∑ i ∈ U, exponent i) := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert i U fresh ih =>
    rw [prod_insert fresh, prod_insert fresh, sum_insert fresh, ih, Nat.cast_mul,
      zpow_add₀ nz, value]
    ring

/-- The contribution from the two groups is |U₊| minus the sum of the selected weights. -/
lemma rational_iff (hx : ∀ n : ℤ, n ≠ 0 → Irrational (x ^ n)) (U : Finset Index) :
    (∃ q : ℚ, (q : ℝ) = ∏ i ∈ U, value x i) ↔
      U.toLeft.card = ∑ j ∈ U.toRight, weight j := by
  have zero : (∑ i ∈ U, exponent i) = 0 ↔ U.toLeft.card = ∑ j ∈ U.toRight, weight j := by
    rw [sum_sum_eq_sum_toLeft_add_sum_toRight]
    simp [exponent, ← Nat.cast_sum, add_neg_eq_zero]
  have nz : x ≠ 0 := by simpa using (hx 1 one_ne_zero).ne_zero
  rw [← zero, product U nz]
  constructor
  · intro h
    by_contra ne
    exact ((hx _ ne).natCast_mul (prod_ne_zero_iff.mpr (fun i _ => positive i))) h
  · intro e
    rw [e, zpow_zero, mul_one]
    exact ⟨↑(∏ i ∈ U, coefficient i), by simp⟩

/-- In a nonempty subset of exponent sum zero, exactly one exponent is negative. -/
lemma one_negative (U : Finset Index) (ne : U.Nonempty)
    (bal : U.toLeft.card = ∑ j ∈ U.toRight, weight j) : U.toRight.card = 1 := by
  have few := card_le_univ U.toLeft
  rw [Fintype.card_fin] at few
  have lower : U.toRight.card * 7 ≤ ∑ j ∈ U.toRight, weight j := by
    simpa using sum_le_sum (s := U.toRight)
      (f := fun _ => 7) (g := weight) (fun j _ => (show ∀ k, 7 ≤ weight k by decide) j)
  have pos := card_pos.mpr ne
  have total := card_toLeft_add_card_toRight (u := U)
  by_cases h : U.toRight.card = 0
  · rw [card_eq_zero.mp h, sum_empty] at bal
    omega
  · omega

abbrev Choice := Σ _ : Fin 11, Finset (Fin 12)

def choices : Finset Choice :=
  univ.sigma fun j => powersetCard (weight j) (univ : Finset (Fin 12))

def selected (c : Choice) : Finset Index := c.2.disjSum {c.1}

lemma count : choices.card = 2422 := by
  simp only [choices, card_sigma, card_powersetCard, card_univ, Fintype.card_fin]
  decide

lemma enumerate (hx : ∀ n : ℤ, n ≠ 0 → Irrational (x ^ n)) :
    choices.card = (qualifying (univ.image (value x))).card := by
  classical
  have inj := distinct hx
  refine card_bij (fun c _ => (selected c).image (value x)) ?_ ?_ ?_
  · intro c hc
    have size := (mem_powersetCard.mp (mem_sigma.mp hc).2).2
    refine mem_filter.mpr ⟨mem_powerset.mpr (image_mono _ (subset_univ _)), ?_, ?_⟩
    · exact image_nonempty.mpr ⟨.inr c.1, by simp [selected]⟩
    · rw [prod_image inj.injOn, rational_iff hx]
      simp [selected, size]
  · rintro ⟨i, A⟩ _ ⟨j, B⟩ _ e
    have same := image_injective inj e
    simp only [selected, disjSum_inj, singleton_inj] at same
    obtain ⟨rfl, rfl⟩ := same
    rfl
  · intro T ht
    obtain ⟨sub, ne, rat⟩ := mem_filter.mp ht
    obtain ⟨U, _, rfl⟩ := subset_image_iff.mp (mem_powerset.mp sub)
    rw [prod_image inj.injOn, rational_iff hx] at rat
    obtain ⟨j, hj⟩ := card_eq_one.mp (one_negative U (image_nonempty.mp ne) rat)
    rw [hj, sum_singleton] at rat
    refine ⟨⟨j, U.toLeft⟩, mem_sigma.mpr ⟨mem_univ _, mem_powersetCard.mpr
      ⟨subset_univ _, rat⟩⟩, ?_⟩
    exact congrArg (image (value x)) (disjSum_eq_iff.mpr ⟨rfl, hj.symm⟩)

public theorem solution : ∃ S : Finset ℝ, S.card = 23 ∧ (qualifying S).card = 2422 := by
  obtain ⟨x, hx⟩ := base_exists
  refine ⟨univ.image (value x), ?_, (enumerate hx).symm.trans count⟩
  rw [card_image_of_injective _ (distinct hx), card_univ]
  simp [Index]

end Bariz.Turkey.MO2023.P5
