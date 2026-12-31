module

public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2025, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3529929p34307842) ·
[Author's solution](https://hakan-karakus.com/problems#2025-turkiye-tst-p3)

## Restatement

Find all functions $f:\mathbb{R}\to\mathbb{R}$ such that for all nonzero real
numbers $x,y$ we have $f(x)\ne 0$ and
$$
\frac{f(x)}{f(y)}+\frac{f(y)}{f(x)}-f\left(\frac{x}{y}-\frac{y}{x}\right)=2.
$$

## Solution

**Answer.** $f(x)=x^2$.

Let $P(x,y)$ denote the assertion in the problem.

**Claim 1.** $f(x)=0\iff x=0$.

*Proof.* The assertion $P(x,x)$ gives $f(0)=0$, while the problem states that
$f(x)\neq0$ for every $x\neq0$. $\square$

**Claim 2.** We have $f(x)=f(y)\iff x^2=y^2$.

*Proof.* The case $xy=0$ follows from Claim 1. If $f(x)=f(y)$ and $xy\ne0$, then
$P(x,y)$ gives $f\left(\frac{x}{y}-\frac{y}{x}\right)=0$. By Claim 1,
$\frac{x}{y}-\frac{y}{x}=0$, so $x^2=y^2$. Conversely, comparing $P(x,y)$ and $P(y,x)$
yields
$$
f\left(\frac{x}{y}-\frac{y}{x}\right)=f\left(\frac{y}{x}-\frac{x}{y}\right).
$$
Since $\frac{x}{y}-\frac{y}{x}$ can take every real value, $f(t)=f(-t)$ for all
$t\in\mathbb{R}$. Hence $x^2=y^2$ implies $f(x)=f(y)$. $\square$

**Lemma.** If nonzero real numbers $a,b$ satisfy $a+\dfrac1a=b+\dfrac1b$, then either
$a=b$ or $ab=1$.

*Proof.*
$$
a+\frac1a=b+\frac1b\implies (a-b)\left(1-\frac1{ab}\right)=0\implies a=b\text{ or
}a=\frac1b.
$$
$\square$

**Claim 3.** There are no $x,y\in\mathbb{R}$ such that $f(y)<0<f(x)$.

*Proof.* Partition $\mathbb{R}\setminus\{0\}$ into $A=\{x:f(x)>0\}$ and
$B=\{x:f(x)<0\}$, and write $x\sim y$ when $x$ and $y$ belong to the same set. If
$x\sim y$, then
$$
f\left(\frac{x}{y}-\frac{y}{x}\right)\geq0,
$$
because $\frac{f(x)}{f(y)}+\frac{f(y)}{f(x)}\geq2$. If $x\not\sim y$, then
$$
f\left(\frac{x}{y}-\frac{y}{x}\right)\leq-4,
$$
because $\frac{f(x)}{f(y)}+\frac{f(y)}{f(x)}\leq-2$. Since the argument on the left is
unchanged by multiplying $x,y$ by the same nonzero $z$, we have $x\sim y$ if and only
if $xz\sim yz$.

For any $u\neq0$, according as $1\sim u$ or $1\not\sim u$, we have either $x\sim
xu\sim xu^2$ or $x\not\sim xu\not\sim xu^2$. In both cases, $x\sim xu^2$. By Claim 2,
$f(1)=f(-1)$, so both $f(u^2)$ and $f(-u^2)$ have the same sign as $f(1)$ for every
nonzero $u$. Hence one of $A$ and $B$ is empty. $\square$

**Claim 4.** For all $x,y\in\mathbb{R}$, we have $f(xy)f(1)=f(x)f(y)$.

*Proof.* The claim is immediate if $x=0$ or $y=0$, so assume that $x,y\neq0$.
Comparing $P(1,y)$ and $P(x,xy)$ gives
$$
\frac{f(1)}{f(y)}+\frac{f(y)}{f(1)}
=\frac{f(x)}{f(xy)}+\frac{f(xy)}{f(x)}.
$$
By the lemma, either
$$
f(xy)f(1)=f(x)f(y)\qquad\text{or}\qquad f(xy)f(y)=f(x)f(1).
$$
Suppose that the first equality fails for some $x,y$. Then $f(xy)f(y)=f(x)f(1)$ and,
symmetrically, $f(xy)f(x)=f(y)f(1)$. Dividing and multiplying these equalities,
respectively, gives $f(x)^2=f(y)^2$ and $f(xy)^2=f(1)^2$. By Claim 3, $f(x)=f(y)$ and
$f(xy)=f(1)$. Claim 2 then gives $x^2=y^2$ and $(xy)^2=1$. Thus $(x,y)$ is one of
$(1,1),(1,-1),(-1,1),(-1,-1)$, but every one of these pairs satisfies
$f(xy)f(1)=f(x)f(y)$, a contradiction. $\square$

Let $c=f(1)$. By Claim 4 and evenness, for $xy\ne0$ we have

$$
f\left(\frac{x^2-y^2}{xy}\right)=\frac{c f(x^2-y^2)}{f(xy)}=\frac{c
f(\sqrt{|x^2-y^2|})^2}{f(x)f(y)}.
$$

Hence the original equation becomes

$$
R(x,y)\qquad(f(x)-f(y))^2=c f(\sqrt{|x^2-y^2|})^2.
$$

Put $z=\sqrt{x^2+y^2}$. Subtracting $R(y,z)$ from $R(x,z)$ gives

$$
(c+1)(f(x)-f(y))(f(x)+f(y))=2f(z)(f(x)-f(y)).
$$

If $x^2\ne y^2$, Claim 2 gives $f(x)\ne f(y)$. Thus $f(z)=k(f(x)+f(y))$, where
$k=(c+1)/2$. Substituting this into $R(x,z)$, we obtain

$$
(1-k)^2 f(x)^2+2k(k-1)f(x)f(y)+(k^2-c)f(y)^2=0.
$$

Fix $y\ne0$ and choose three distinct positive values of $x$ different from $|y|$. By
Claim 2, we have three distinct roots of a polynomial of degree at most two in $f(x)$.
Hence every coefficient vanishes, giving $k=c=1$.

Define $g(t)=f(\sqrt t)$ for $t\ge0$. We have $g(st)=g(s)g(t)$ by Claim 4 and
$g(s+t)=g(s)+g(t)$ for distinct positive $s,t$. For $s>2t>0$,

$$
g(s)+g(2t)=g(s+2t)=g(s+t)+g(t)=g(s)+2g(t),
$$

so the latter identity holds for $s=t$ as well. Also $g(0)=0$.

Since $g(t)=g(\sqrt t)^2\ge0$, additivity implies that $g$ is nondecreasing. As
$g(1)=1$, it fixes every nonnegative rational, hence every nonnegative real number.
Therefore $f(x)=g(x^2)=x^2$, which indeed satisfies the equation. $\square$

## Formalization

Write $c=f(1)\ne 0$. Taking $x=y$ gives $f(0)=0$. Clearing denominators gives
$$
(f(x)-f(y))^2=f(x/y-y/x)f(x)f(y).
$$
Thus $f(x)=f(y)$ exactly when $x^2=y^2$. This also holds if either input is zero.

The pairs $(xy,y)$ and $(x,1)$ have the same ratio. Eliminating $f(x-1/x)$ gives
$$
(c f(xy)-f(x)f(y))(f(xy)f(x)-c f(y))=0.
$$
First set $y=x$. If the second factor vanishes, then $f(x^2)=c$, so $x^2=1$
and $f(x)=c$. In either case $c f(x^2)=f(x)^2$.

Now suppose the first factor is nonzero. The second must vanish both before and
after swapping $x,y$, giving $f(x)^2=f(y)^2$. By the square identity this means
$f(x^2)=f(y^2)$, so $x^2=y^2$. Then $f(xy)=f(x^2)$ and $f(y)=f(x)$, so the
first factor vanishes after all. Thus $c f(xy)=f(x)f(y)$, even for zero inputs.

Set $g(t)=f(\sqrt t)$ for $t\ge 0$. This function is injective. Applying the
product identity twice to the cleared equation gives, for $u,v>0$,
$$
(g(u)-g(v))^2=c^2 f(u-v).
$$
Hence three equally spaced positive inputs have equally spaced images. Indeed,
the two successive differences have equal squares, and opposite differences
would give equal images at the endpoints, forcing all three inputs to coincide.

For $x>0$ write $a=g(x)$ and $b=g(2x)$. The arithmetic progression at
$x,2x,3x,4x$ gives $g(4x)=3b-2a$. The product identity gives $a g(4x)=b^2$.
Thus $(b-a)(b-2a)=0$, and injectivity leaves $g(2x)=2g(x)$.

Using $u=2,v=1$ in the difference equation now gives $c^2=c^3$, so $c=1$.
The midpoint rule and doubling give $g(u+v)=g(u)+g(v)$, also valid at zero.
Since $f(z^2)=f(z)^2$, the values of $g$ are nonnegative, so $g$ is increasing.
It fixes $1$ and hence each natural number. Thus $nx$ and $g(nx)=n g(x)$ lie
between the same consecutive integers for every positive integer $n$. This forces
$g(x)=x$. Finally $f(x)=g(x^2)=x^2$ for all real $x$, which works by expansion.
-/

namespace Bariz.Turkey.TST2025.P3

/-- The nonvanishing condition and the functional equation for nonzero inputs. -/
@[expose] public def IsSolution (f : ℝ → ℝ) : Prop :=
  (∀ x, x ≠ 0 → f x ≠ 0) ∧
    ∀ x y, x ≠ 0 → y ≠ 0 → f x / f y + f y / f x - f (x / y - y / x) = 2

variable {f : ℝ → ℝ} {x y z : ℝ}

namespace IsSolution

lemma zero (h : IsSolution f) : f 0 = 0 := by
  have eq := h.2 1 1 one_ne_zero one_ne_zero
  rw [div_self (h.1 1 one_ne_zero), sub_self] at eq
  linarith

lemma zero_iff (h : IsSolution f) : f x = 0 ↔ x = 0 :=
  ⟨fun eq => by_contra fun ne => h.1 x ne eq, fun eq => eq.symm ▸ h.zero⟩

/-- Clear the denominators to expose the square of a difference. -/
lemma difference (h : IsSolution f) (hx : x ≠ 0) (hy : y ≠ 0) :
    (f x - f y) ^ 2 = f (x / y - y / x) * (f x * f y) := by
  have eq := h.2 x y hx hy
  generalize f (x / y - y / x) = z at eq ⊢
  field_simp [h.1 x hx, h.1 y hy] at eq
  linarith only [eq]

/-- The function takes the same value exactly on pairs with the same square. -/
lemma equal_iff (h : IsSolution f) : f x = f y ↔ x ^ 2 = y ^ 2 := by
  by_cases hx : x = 0
  · simp [hx, h.zero, eq_comm (a := (0 : ℝ)), h.zero_iff]
  by_cases hy : y = 0
  · simp [hy, h.zero, h.zero_iff]
  rw [← sub_eq_zero, ← sq_eq_zero_iff, h.difference hx hy, mul_eq_zero,
    or_iff_left (mul_ne_zero (h.1 x hx) (h.1 y hy)), h.zero_iff, sub_eq_zero,
    div_eq_div_iff hy hx, sq, sq]

/-- The pairs (xy,y) and (x,1) have the same ratio. Equating the two
expressions for f(x−1/x) leaves two possibilities. -/
lemma alternatives (h : IsSolution f) (hx : x ≠ 0) (hy : y ≠ 0) :
    f (x * y) * f 1 = f x * f y ∨ f (x * y) * f x = f y * f 1 := by
  have first := h.difference (mul_ne_zero hx hy) hy
  have second := h.difference hx one_ne_zero
  have ratio : x * y / y - y / (x * y) = x / 1 - 1 / x := by field_simp
  rw [ratio] at first
  rw [← sub_eq_zero, ← sub_eq_zero (a := f (x * y) * f x), ← mul_eq_zero]
  linear_combination (f x * f 1) * first - (f (x * y) * f y) * second

/-- When y = x the second alternative forces x² = 1. -/
lemma square (h : IsSolution f) (x : ℝ) : f (x ^ 2) * f 1 = f x ^ 2 := by
  by_cases hx : x = 0
  · simp [hx, h.zero]
  rcases h.alternatives hx hx with direct | other
  · simpa only [sq] using direct
  have eq : f (x ^ 2) = f 1 := by
    rw [sq]
    exact mul_right_cancel₀ (h.1 x hx) (other.trans (mul_comm _ _))
  have unit := (sq_eq_sq₀ (sq_nonneg x) zero_le_one).mp (h.equal_iff.mp eq)
  have same : f x = f 1 := h.equal_iff.mpr (by rw [unit, one_pow])
  rw [eq, same, sq]

/-- If the first alternative failed, interchanging x and y would force
f(x)² = f(y)², hence x² = y². This reduces to the preceding square case. -/
lemma product (h : IsSolution f) (x y : ℝ) : f (x * y) * f 1 = f x * f y := by
  by_cases hx : x = 0
  · simp [hx, h.zero]
  by_cases hy : y = 0
  · simp [hy, h.zero]
  by_contra ne
  have left := (h.alternatives hx hy).resolve_left ne
  have swapped := h.alternatives hy hx
  rw [mul_comm y x, mul_comm (f y) (f x)] at swapped
  have right := swapped.resolve_left ne
  have same : f x ^ 2 = f y ^ 2 := by
    apply mul_right_cancel₀ (h.1 1 one_ne_zero)
    linear_combination f y * left - f x * right
  have eq : f (x ^ 2) = f (y ^ 2) := by
    apply mul_right_cancel₀ (h.1 1 one_ne_zero)
    rw [h.square, h.square, same]
  have xy := (sq_eq_sq₀ (sq_nonneg x) (sq_nonneg y)).mp (h.equal_iff.mp eq)
  have diag : f (x * y) = f (x ^ 2) := h.equal_iff.mpr (by rw [mul_pow, ← xy, sq (x ^ 2)])
  exact ne (by rw [diag, h.square, ← h.equal_iff.mpr xy, sq])

/-- The squared difference of values depends only on x²−y². -/
lemma gap (h : IsSolution f) (hx : x ≠ 0) (hy : y ≠ 0) :
    (f x - f y) ^ 2 = f (x ^ 2 - y ^ 2) * f 1 ^ 2 := by
  have cancel : (x / y - y / x) * (x * y) = x ^ 2 - y ^ 2 := by field_simp
  rw [h.difference hx hy, ← h.product x y, ← mul_assoc, ← h.product, cancel,
    mul_assoc, sq (f 1)]

/-- Work with the squared input so that equal gaps give equal squared differences. -/
noncomputable def g (f : ℝ → ℝ) (t : ℝ) : ℝ := f (Real.sqrt t)

lemma g_inj (h : IsSolution f) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    g f x = g f y ↔ x = y := by
  unfold g
  rw [h.equal_iff, Real.sq_sqrt hx, Real.sq_sqrt hy]

lemma g_gap (h : IsSolution f) (hx : 0 < x) (hy : 0 < y) :
    (g f x - g f y) ^ 2 = f (x - y) * f 1 ^ 2 := by
  unfold g
  rw [h.gap (Real.sqrt_pos.mpr hx).ne' (Real.sqrt_pos.mpr hy).ne',
    Real.sq_sqrt hx.le, Real.sq_sqrt hy.le]

/-- Three equally spaced positive inputs give three equally spaced outputs. -/
lemma midpoint (h : IsSolution f) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (mid : x + z = 2 * y) : g f x + g f z = 2 * g f y := by
  have equal : (g f x - g f y) ^ 2 = (g f y - g f z) ^ 2 := by
    rw [h.g_gap hx hy, h.g_gap hy hz, show x - y = y - z by linarith]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp equal with same | opposite
  · linarith
  · have eq := (h.g_inj hx.le hz.le).mp (by linarith)
    have xy : x = y := by linarith
    rw [← eq, xy, two_mul]

/-- The four values at x, 2x, 3x, 4x are in arithmetic progression.
The values at x, 2x, 4x are also in geometric progression. -/
lemma double (h : IsSolution f) (hx : 0 < x) : g f (2 * x) = 2 * g f x := by
  have first := h.midpoint hx (y := 2 * x) (z := 3 * x) (by positivity) (by positivity) (by ring)
  have second := h.midpoint (x := 2 * x) (y := 3 * x) (z := 4 * x)
    (by positivity) (by positivity) (by positivity) (by ring)
  have geometric : g f x * g f (4 * x) = g f (2 * x) ^ 2 := by
    unfold g
    rw [← h.product, ← h.square, Real.sq_sqrt (by positivity), ← Real.sqrt_mul hx.le,
      show x * (4 * x) = (2 * x) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have factored : (g f (2 * x) - g f x) * (g f (2 * x) - 2 * g f x) = 0 := by
    linear_combination 2 * g f x * first + g f x * second - geometric
  have ne : g f (2 * x) ≠ g f x := (h.g_inj (by positivity) hx.le).not.mpr (by linarith)
  exact sub_eq_zero.mp ((mul_eq_zero.mp factored).resolve_left (sub_ne_zero.mpr ne))

lemma one (h : IsSolution f) : f 1 = 1 := by
  have gap := h.g_gap (show (0 : ℝ) < 2 by norm_num) zero_lt_one
  have twice := h.double zero_lt_one
  rw [mul_one] at twice
  rw [twice, show (2 : ℝ) - 1 = 1 by norm_num, show g f 1 = f 1 by simp [g]] at gap
  apply mul_right_cancel₀ (pow_ne_zero 2 (h.1 1 one_ne_zero))
  linarith only [gap]

lemma nonneg (h : IsSolution f) (hx : 0 ≤ x) : 0 ≤ f x := by
  have eq := h.square (Real.sqrt x)
  rw [Real.sq_sqrt hx, h.one, mul_one] at eq
  exact eq.symm ▸ sq_nonneg _

lemma add (h : IsSolution f) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    g f (x + y) = g f x + g f y := by
  rcases hx.eq_or_lt with eq | posx
  · simp [← eq, g, h.zero]
  rcases hy.eq_or_lt with eq | posy
  · simp [← eq, g, h.zero]
  have pos : 0 < (x + y) / 2 := by positivity
  have mid := h.midpoint posx pos posy (by ring)
  rw [mid, ← h.double pos, mul_div_cancel₀ _ two_ne_zero]

/-- Additivity and nonnegativity make g increasing on the nonnegative reals. -/
lemma monotone (h : IsSolution f) (hx : 0 ≤ x) (le : x ≤ y) : g f x ≤ g f y := by
  have eq := h.add hx (sub_nonneg.mpr le)
  rw [add_sub_cancel] at eq
  rw [eq]
  exact le_add_of_nonneg_right (h.nonneg (Real.sqrt_nonneg _))

lemma nat_mul (h : IsSolution f) (n : ℕ) (hx : 0 ≤ x) :
    g f (n * x) = n * g f x := by
  induction n with
  | zero => simp [g, h.zero]
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, h.add (by positivity) hx, ih, add_mul, one_mul]

lemma nat (h : IsSolution f) (m : ℕ) : g f m = m := by
  simpa [g, h.one] using h.nat_mul m zero_le_one

/-- Both nx and n g(x) lie between the same two consecutive integers, for every n.
A nonzero gap between x and g(x) would eventually grow larger than one. -/
lemma fixed (h : IsSolution f) (hx : 0 ≤ x) : g f x = x := by
  by_contra ne
  have pos := abs_pos.mpr (sub_ne_zero.mpr ne)
  obtain ⟨n, large⟩ := exists_nat_gt (1 / |g f x - x|)
  have gap := (div_lt_iff₀ pos).mp large
  let m := ⌊(n : ℝ) * x⌋₊
  have lo : (m : ℝ) ≤ n * x := Nat.floor_le (by positivity)
  have hi : (n : ℝ) * x ≤ (↑(m + 1) : ℝ) := by
    rw [Nat.cast_succ]
    exact (Nat.lt_floor_add_one _).le
  have left := h.monotone (by positivity) lo
  have right := h.monotone (by positivity) hi
  rw [h.nat, h.nat_mul n hx] at left
  rw [h.nat, h.nat_mul n hx, Nat.cast_succ] at right
  rw [Nat.cast_succ] at hi
  rw [← abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n), ← abs_mul, mul_sub] at gap
  exact gap.not_ge (abs_le.mpr ⟨by linarith, by linarith⟩)

end IsSolution

public theorem solution (f : ℝ → ℝ) : IsSolution f ↔ ∀ x, f x = x ^ 2 := by
  constructor
  · intro h x
    have same : f x = f (Real.sqrt (x ^ 2)) :=
      h.equal_iff.mpr (Real.sq_sqrt (sq_nonneg x)).symm
    exact same.trans (h.fixed (sq_nonneg x))
  · intro formula
    constructor
    · intro x hx
      rw [formula]
      exact pow_ne_zero _ hx
    · intro x y hx hy
      rw [formula, formula, formula]
      field_simp
      ring

end Bariz.Turkey.TST2025.P3
