module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Positive.Ring

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith

/-!
# Turkey Mathematical Olympiad 2024, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3463949p33476815)

## Restatement

Find all functions $f:\mathbb R_{>0}\to\mathbb R_{>0}$ such that for all $x,y,z>0$,
$$
\left\{\frac{f(x)}{f(y)}\right\}+\left\{\frac{f(y)}{f(z)}\right\}
+\left\{\frac{f(z)}{f(x)}\right\}
=\left\{\frac{x}{y}\right\}+\left\{\frac{y}{z}\right\}+\left\{\frac{z}{x}\right\},
$$
where $\{t\}=t-\lfloor t\rfloor$ is the fractional part of $t$.

## Solution

**Answer.** $f(x)=cx$ for an arbitrary constant $c>0$.

Fix $x,y>0$ and take $z=Nx$ for a positive integer $N$. Since $\{z/x\}=0$
and the terms on the left are nonnegative,
$$
\left\{\frac{f(x)}{f(y)}\right\}
\le \left\{\frac{x}{y}\right\}+\left\{\frac{y}{Nx}\right\}
\le \left\{\frac{x}{y}\right\}+\frac{y}{Nx}.
$$
The last term can be made arbitrarily small. Thus none of the three fractional
parts increases under $f$. Their sum is unchanged, so each is preserved.

Set $c=f(1)$. For any integer $N>1$, using $(N,1)$ and $(1,N)$ gives
$$
\left\{\frac{f(N)}{c}\right\}=0,\qquad
\left\{\frac{c}{f(N)}\right\}=\frac1N.
$$
The first ratio is a positive integer. It cannot be $1$ by the second equality.
Hence $c/f(N)$ lies strictly between $0$ and $1$, so $c/f(N)=1/N$ and $f(N)=cN$.

Now fix $x>0$ and choose an integer $N>\max(1,x,f(x)/c)$. Both $x/N$ and
$f(x)/f(N)$ lie strictly between $0$ and $1$. Their fractional parts agree,
so $f(x)/(cN)=x/N$, giving $f(x)=cx$.

Conversely, every $c>0$ works because the common factor cancels in each ratio.
$\square$
-/

namespace Bariz.Turkey.MO2024.P5

public abbrev PosReal := {x : ℝ // 0 < x}

/-- The fractional part of the ratio of two positive real numbers. -/
@[expose] public noncomputable def fracRatio (x y : PosReal) : ℝ := Int.fract (x.val / y.val)

@[expose] public def IsSolution (f : PosReal → PosReal) : Prop :=
  ∀ x y z, fracRatio (f x) (f y) + fracRatio (f y) (f z) + fracRatio (f z) (f x) =
    fracRatio x y + fracRatio y z + fracRatio z x

variable {x y : PosReal} {f : PosReal → PosReal}

lemma ratio_nonneg (x y : PosReal) : 0 ≤ fracRatio x y :=
  Int.fract_nonneg _

lemma ratio_of_lt (h : x.val < y.val) : fracRatio x y = x.val / y.val :=
  Int.fract_eq_self.mpr ⟨(div_pos x.property y.property).le, (div_lt_one y.property).mpr h⟩

/-- Take a positive integer multiple of $x$ above any prescribed bound. -/
lemma large_multiple (x : PosReal) (bound : ℝ) :
    ∃ z : PosReal, bound < z.val ∧ fracRatio z x = 0 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max 0 (bound / x.val))
  obtain ⟨pos, large⟩ := max_lt_iff.mp hN
  refine ⟨⟨N * x.val, mul_pos pos x.property⟩, (div_lt_iff₀ x.property).mp large, ?_⟩
  change Int.fract ((N : ℝ) * x.val / x.val) = 0
  rw [mul_div_cancel_right₀ _ x.property.ne', Int.fract_natCast]

/-- If the first term increased by $δ$, taking $z=Nx$ with $y/z<δ$ would
make the right side smaller than the first term on the left. -/
lemma IsSolution.ratio_le (h : IsSolution f) (x y : PosReal) :
    fracRatio (f x) (f y) ≤ fracRatio x y := by
  by_contra! increase
  let δ := fracRatio (f x) (f y) - fracRatio x y
  have pos : 0 < δ := sub_pos.mpr increase
  obtain ⟨z, large, zero⟩ := large_multiple x (y.val / δ)
  have small : y.val / z.val < δ := by
    rw [div_lt_iff₀ z.property, mul_comm]
    exact (div_lt_iff₀ pos).mp large
  have bound : fracRatio y z ≤ y.val / z.val :=
    sub_le_self _ (Int.cast_nonneg (Int.floor_nonneg.mpr (div_pos y.property z.property).le))
  have eq := h x y z
  rw [zero, add_zero] at eq
  have lower : δ ≤ fracRatio y z := by
    unfold δ
    linarith only [eq, ratio_nonneg (f y) (f z), ratio_nonneg (f z) (f x)]
  exact small.not_ge (lower.trans bound)

/-- Since no term increases and their sum is fixed, each term stays the same. -/
lemma IsSolution.preserves (h : IsSolution f) (x y : PosReal) :
    fracRatio (f x) (f y) = fracRatio x y := by
  linarith only [h x y x, h.ratio_le x y, h.ratio_le y x, h.ratio_le x x]

/-- For an integer $N>1$, use the two ratios $N/1$ and $1/N$ in turn. -/
lemma IsSolution.at_integer (h : IsSolution f) (N : PosReal)
    (large : 1 < N.val) (integer : fracRatio N 1 = 0) : (f N).val = (f 1).val * N.val := by
  have zero := (h.preserves N 1).trans integer
  have reciprocal := h.preserves 1 N
  rw [ratio_of_lt (x := 1) (y := N) large, Positive.val_one] at reciprocal
  have lt : (f 1).val < (f N).val := by
    rcases lt_trichotomy (f 1).val (f N).val with smaller | same | larger
    · exact smaller
    · have eq : f 1 = f N := Subtype.ext same
      rw [eq, fracRatio, div_self (f N).property.ne', Int.fract_one] at reciprocal
      exact ((one_div_pos.mpr N.property).ne reciprocal).elim
    · rw [ratio_of_lt larger] at zero
      exact ((div_pos (f N).property (f 1).property).ne' zero).elim
  rw [ratio_of_lt lt, div_eq_div_iff (f N).property.ne' N.property.ne', one_mul] at reciprocal
  exact reciprocal.symm

/-- Choose $N$ so large that $x/N$ and $f(x)/f(N)$ are both less than one. -/
lemma IsSolution.scale (h : IsSolution f) (x : PosReal) : f x = f 1 * x := by
  obtain ⟨N, large, integer⟩ := large_multiple 1 (max 1 (max x.val ((f x).val / (f 1).val)))
  obtain ⟨one_lt, both⟩ := max_lt_iff.mp large
  obtain ⟨x_lt, ratio_lt⟩ := max_lt_iff.mp both
  have value := h.at_integer N one_lt integer
  have fx_lt : (f x).val < (f N).val := by
    rw [value, mul_comm]
    exact (div_lt_iff₀ (f 1).property).mp ratio_lt
  have eq := h.preserves x N
  rw [ratio_of_lt fx_lt, ratio_of_lt x_lt, div_eq_div_iff (f N).property.ne' N.property.ne',
    value, ← mul_assoc, mul_comm x.val] at eq
  exact Subtype.ext (mul_right_cancel₀ N.property.ne' eq)

/-- The solutions are precisely the positive multiples of the identity. -/
public theorem solution (f : PosReal → PosReal) :
    IsSolution f ↔ ∃ c : PosReal, ∀ x, f x = c * x := by
  constructor
  · exact fun h => ⟨f 1, h.scale⟩
  · rintro ⟨c, hc⟩ x y z
    simp only [hc, fracRatio, Positive.val_mul, mul_div_mul_left _ _ c.property.ne']

end Bariz.Turkey.MO2024.P5
