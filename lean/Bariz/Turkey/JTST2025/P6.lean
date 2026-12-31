module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Order.Bounds.Defs

import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey JBMO Team Selection Test 2025, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3566373p34801452)

## Restatement

Find the minimum value of
$$
f(x,y,z)=\frac{x^3+1}{(y-1)(z+1)}+\frac{y^3+1}{(z-1)(x+1)}
+\frac{z^3+1}{(x-1)(y+1)}
$$
for real numbers $x,y,z>1$.

## Solution

**Answer.** The minimum is $9$, attained only at $x=y=z=2$.

For $n\ge 1$, take $a_1,\ldots,a_n>1$ with indices read cyclically. We prove
$$
\sum_{i=1}^n \frac{a_i^3+1}{(a_{i+1}-1)(a_{i-1}+1)}\ge 3n.
$$

Set $u_i=\frac{(a_i-1)(a_i+1)}{(a_{i+1}-1)(a_{i-1}+1)}$. Each factor
$a_i-1$ and $a_i+1$ occurs once above and once below in the product.
Thus $\prod_i u_i=1$, so AM–GM gives $\sum_i u_i\ge n$.

The identity
$$
a_i^3+1=3(a_i-1)(a_i+1)+(a_i+1)(a_i-2)^2
$$
shows that the $i$th summand is at least $3u_i$, with equality exactly when
$a_i=2$. Adding gives the bound. Taking all $a_i=2$ makes every summand $3$,
so the minimum is $3n$ and this is the only equality case.

For $n=3$ we recover $f(x,y,z)$, with minimum $9$ at $x=y=z=2$. $\square$
-/

namespace Bariz.Turkey.JTST2025.P6

variable {n : ℕ} {a : Fin n → ℝ}

/-- Pair the successor's minus factor with the predecessor's plus factor. -/
@[expose] public noncomputable def denominator (a : Fin n → ℝ) (i : Fin n) : ℝ :=
  (a (finRotate n i) - 1) * (a ((finRotate n).symm i) + 1)

@[expose] public noncomputable def cyclicSum (a : Fin n → ℝ) : ℝ :=
  ∑ i, (a i ^ 3 + 1) / denominator a i

noncomputable def ratio (a : Fin n → ℝ) (i : Fin n) : ℝ :=
  (a i - 1) * (a i + 1) / denominator a i

noncomputable def remainder (a : Fin n → ℝ) (i : Fin n) : ℝ :=
  (a i + 1) * (a i - 2) ^ 2 / denominator a i

lemma denominator_pos (ha : ∀ i, 1 < a i) (i : Fin n) : 0 < denominator a i :=
  mul_pos (sub_pos.mpr (ha _)) (add_pos (zero_lt_one.trans (ha _)) zero_lt_one)

/-- Both cyclic shifts leave the product of their respective factors unchanged. -/
lemma ratio_product (ha : ∀ i, 1 < a i) : ∏ i, ratio a i = 1 := by
  have den : 0 < ∏ i, denominator a i := Finset.prod_pos fun i _ => denominator_pos ha i
  unfold ratio
  rw [Finset.prod_div_distrib, div_eq_one_iff_eq den.ne']
  unfold denominator
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Equiv.prod_comp (finRotate n) (fun i => a i - 1),
    Equiv.prod_comp (finRotate n).symm (fun i => a i + 1)]

/-- Apply AM–GM with all weights equal to one. -/
lemma ratio_sum (hn : 0 < n) (ha : ∀ i, 1 < a i) : (n : ℝ) ≤ ∑ i, ratio a i := by
  have pos : 0 < ∑ _ : Fin n, (1 : ℝ) := by simpa using hn
  have nonneg (i : Fin n) : 0 ≤ ratio a i :=
    (div_pos (mul_pos (sub_pos.mpr (ha i)) (add_pos (zero_lt_one.trans (ha i)) zero_lt_one))
      (denominator_pos ha i)).le
  have mean := Real.geom_mean_le_arith_mean Finset.univ (fun _ => 1) (ratio a)
    (fun _ _ => zero_le_one) pos (fun i _ => nonneg i)
  rw [le_div_iff₀ pos] at mean
  simpa [ratio_product ha] using mean

/-- Split every numerator using $x^3+1=3(x-1)(x+1)+(x+1)(x-2)^2$. -/
lemma decompose (a : Fin n → ℝ) :
    cyclicSum a = 3 * (∑ i, ratio a i) + ∑ i, remainder a i := by
  rw [cyclicSum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold ratio remainder
  ring

lemma remainder_properties (ha : ∀ i, 1 < a i) (i : Fin n) :
    0 ≤ remainder a i ∧ (remainder a i = 0 ↔ a i = 2) := by
  have factor : 0 < a i + 1 := add_pos (zero_lt_one.trans (ha i)) zero_lt_one
  have den := denominator_pos ha i
  unfold remainder
  refine ⟨by positivity, ?_⟩
  rw [div_eq_zero_iff, or_iff_left den.ne', mul_eq_zero_iff_left factor.ne',
    sq_eq_zero_iff, sub_eq_zero]

lemma all_twos : cyclicSum (fun _ : Fin n => 2) = 3 * (n : ℝ) := by
  norm_num [cyclicSum, denominator, mul_comm]

/-- The minimum is reached precisely when all the remainders vanish. -/
public theorem cyclic_bound (hn : 0 < n) (ha : ∀ i, 1 < a i) :
    3 * (n : ℝ) ≤ cyclicSum a ∧ (cyclicSum a = 3 * (n : ℝ) ↔ ∀ i, a i = 2) := by
  have mean : 3 * (n : ℝ) ≤ 3 * ∑ i, ratio a i :=
    mul_le_mul_of_nonneg_left (ratio_sum hn ha) (by norm_num)
  have nonneg := fun i (_ : i ∈ Finset.univ) => (remainder_properties ha i).1
  have sum := Finset.sum_nonneg nonneg
  refine ⟨?_, ?_, ?_⟩
  · rw [decompose]
    exact mean.trans (le_add_of_nonneg_right sum)
  · intro eq i
    rw [decompose] at eq
    have zero : ∑ j, remainder a j = 0 := by linarith only [eq, mean, sum]
    exact (remainder_properties ha i).2.mp
      ((Finset.sum_eq_zero_iff_of_nonneg nonneg).mp zero i (Finset.mem_univ i))
  · intro all
    rw [show a = fun _ => 2 from funext all, all_twos]

public theorem cyclic_minimum (n : ℕ) (hn : 0 < n) :
    IsLeast {v : ℝ | ∃ a : Fin n → ℝ, (∀ i, 1 < a i) ∧ cyclicSum a = v} (3 * (n : ℝ)) := by
  refine ⟨⟨fun _ => 2, fun _ => by norm_num, all_twos⟩, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  exact (cyclic_bound hn ha).1

/-! ### The three-variable problem -/

@[expose] public noncomputable def f (x y z : ℝ) : ℝ :=
  (x ^ 3 + 1) / ((y - 1) * (z + 1)) +
  (y ^ 3 + 1) / ((z - 1) * (x + 1)) +
  (z ^ 3 + 1) / ((x - 1) * (y + 1))

lemma cyclic_three (a : Fin 3 → ℝ) : cyclicSum a = f (a 0) (a 1) (a 2) := by
  rw [cyclicSum, Fin.sum_univ_three]
  rfl

variable {x y z : ℝ}

lemma triple_gt_one (hx : 1 < x) (hy : 1 < y) (hz : 1 < z) :
    ∀ i, 1 < ![x, y, z] i := by
  simp [Fin.forall_fin_succ, hx, hy, hz]

public theorem equality_iff (hx : 1 < x) (hy : 1 < y) (hz : 1 < z) :
    f x y z = 9 ↔ x = 2 ∧ y = 2 ∧ z = 2 := by
  have eq := (cyclic_bound (by decide) (triple_gt_one hx hy hz)).2
  norm_num [cyclic_three, Fin.forall_fin_succ] at eq
  exact eq

public theorem solution :
    IsLeast {v : ℝ | ∃ x y z : ℝ, 1 < x ∧ 1 < y ∧ 1 < z ∧ f x y z = v} 9 := by
  have least := cyclic_minimum 3 (by decide)
  norm_num at least
  obtain ⟨⟨a, ha, value⟩, lower⟩ := least
  refine ⟨⟨a 0, a 1, a 2, ha 0, ha 1, ha 2, (cyclic_three a).symm.trans value⟩, ?_⟩
  rintro _ ⟨x, y, z, hx, hy, hz, rfl⟩
  exact lower ⟨![x, y, z], triple_gt_one hx hy hz, cyclic_three _⟩

end Bariz.Turkey.JTST2025.P6
