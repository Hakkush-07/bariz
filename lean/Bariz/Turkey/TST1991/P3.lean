module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 1991, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h396477p2204784)

## Restatement

For real $x$ with $|x|<1$, let $f(x)=\sum_{i=1}^{\infty}a_i x^i$,
where each $a_i$ is a digit in $\{0,1,\ldots,9\}$.
Suppose that $f(1/10)$ is rational.
Prove that $f(x)=p(x)/q(x)$ on this interval for some polynomials
$p,q$ with integer coefficients.

## Solution

Let $r_n=0.a_{n+1}a_{n+2}\ldots$ be the decimal obtained by dropping
the first $n$ digits. Then $0\le r_n\le1$ and
$$
10r_n=a_{n+1}+r_{n+1}.
$$
If $d$ is the denominator of $r_0=f(1/10)$, this relation shows by
induction that $dr_n$ is an integer. There are only $d+1$ possible
values, so $r_m=r_{m+k}$ for some $m\ge0$ and $k>0$.

If any tail is $0$, all later tails are $0$. Likewise, a tail equal
to $1$ forces all later tails to be $1$. Thus $0$ and $1$ cannot both
occur, and any two tails differ by less than $1$. Now if $r_i=r_j$ then
$$
a_{i+1}-a_{j+1}=r_{j+1}-r_{i+1}.
$$
This integer has absolute value less than $1$, so it is zero. Hence
the next digits agree and the following tails are equal too. Starting
with $r_m=r_{m+k}$ and repeating gives $a_{i+k}=a_i$ for all $i>m$.

Write $S_n(x)=\sum_{i=1}^n a_i x^i$. The two series left after removing
the first $m+k$ and the first $m$ terms now satisfy
$$
f(x)-S_{m+k}(x)=x^k\bigl(f(x)-S_m(x)\bigr).
$$
Consequently
$$
f(x)=\frac{S_{m+k}(x)-x^k S_m(x)}{1-x^k}.
$$
Both polynomials have integer coefficients and the denominator is
nonzero for $|x|<1$. $\square$

## Formalization

The sequence starts at index $0$, so $a(n)$ is the digit multiplying $x^{n+1}$.
-/

namespace Bariz.Turkey.TST1991.P3

open Finset Polynomial

private lemma decimal (a : ℕ → ℕ) (digits : ∀ i, a i ≤ 9) :
    ∃ r : ℕ → ℝ, r 0 = ∑' j, (a j : ℝ) * (1 / 10) ^ (j + 1) ∧
      (∀ n, 0 ≤ r n ∧ r n ≤ 1) ∧ ∀ n, 10 * r n = a n + r (n + 1) := by
  let u (n j : ℕ) := (a (j + n) : ℝ) * (1 / 10) ^ (j + 1)
  have major : HasSum (fun j : ℕ => (9 / 10 : ℝ) * (1 / 10) ^ j) 1 := by
    have h := (hasSum_geometric_of_lt_one (r := (1 / 10 : ℝ)) (by norm_num)
      (by norm_num)).mul_left (9 / 10)
    norm_num at h
    exact h
  have nonneg (n j : ℕ) : 0 ≤ u n j := by unfold u; positivity
  have le (n j : ℕ) : u n j ≤ (9 / 10 : ℝ) * (1 / 10) ^ j := by
    have h : (a (j + n) : ℝ) ≤ 9 := by exact_mod_cast digits (j + n)
    unfold u
    calc
      _ ≤ 9 * (1 / 10 : ℝ) ^ (j + 1) := mul_le_mul_of_nonneg_right h (by positivity)
      _ = _ := by rw [pow_succ]; ring
  have hs (n : ℕ) : Summable (u n) :=
    Summable.of_nonneg_of_le (nonneg n) (le n) major.summable
  refine ⟨fun n => ∑' j, u n j, rfl, fun n => ⟨tsum_nonneg (nonneg n), ?_⟩, ?_⟩
  · exact ((hs n).tsum_le_tsum (le n) major.summable).trans_eq major.tsum_eq
  · intro n
    dsimp only
    rw [(hs n).tsum_eq_zero_add, mul_add, ← tsum_mul_left]
    congr 1
    · unfold u
      simp
      ring
    · apply tsum_congr
      intro j
      unfold u
      rw [show j + 1 + n = j + (n + 1) by omega, pow_succ _ (j + 1)]
      ring

private lemma repetition (a : ℕ → ℕ) (r : ℕ → ℝ) (q : ℚ) (start : r 0 = q)
    (bounds : ∀ n, 0 ≤ r n ∧ r n ≤ 1) (step : ∀ n, 10 * r n = a n + r (n + 1)) :
    ∃ m n, m < n ∧ r m = r n := by
  have hd : 0 < (q.den : ℝ) := by exact_mod_cast q.den_pos
  have integral (n : ℕ) : ∃ z : ℤ, (q.den : ℝ) * r n = z := by
    induction n with
    | zero =>
      refine ⟨q.num, ?_⟩
      rw [start]
      exact_mod_cast q.den_mul_eq_num
    | succ n ih =>
      obtain ⟨z, hz⟩ := ih
      refine ⟨10 * z - q.den * (a n : ℤ), ?_⟩
      push_cast
      rw [← hz, show r (n + 1) = 10 * r n - a n by linarith [step n]]
      ring
  choose z hz using integral
  have mem (n : ℕ) : z n ∈ Set.Icc (0 : ℤ) q.den := by
    have h₀ := mul_nonneg hd.le (bounds n).1
    have h₁ := mul_le_mul_of_nonneg_left (bounds n).2 hd.le
    rw [hz n] at h₀ h₁
    rw [mul_one] at h₁
    exact ⟨by exact_mod_cast h₀, by exact_mod_cast h₁⟩
  obtain ⟨i, j, ne, he⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n => (⟨z n, mem n⟩ : Set.Icc (0 : ℤ) q.den))
  have e : r i = r j := by
    apply mul_left_cancel₀ hd.ne'
    rw [hz, hz, show z i = z j from congrArg Subtype.val he]
  rcases lt_or_gt_of_ne ne with h | h
  · exact ⟨i, j, h, e⟩
  · exact ⟨j, i, h, e.symm⟩

private lemma periodic (a : ℕ → ℕ) (digits : ∀ i, a i ≤ 9) (q : ℚ)
    (hq : ∑' j, (a j : ℝ) * (1 / 10) ^ (j + 1) = q) :
    ∃ m k : ℕ, 0 < k ∧ ∀ t, a (t + (m + k)) = a (t + m) := by
  obtain ⟨r, hr, bounds, step⟩ := decimal a digits
  obtain ⟨m, n, lt, eq⟩ := repetition a r q (hr.trans hq) bounds step
  have constant (i : ℕ) (hi : r i = 0 ∨ r i = 1) (j : ℕ) : r (i + j) = r i := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have digit : (a (i + j) : ℝ) ≤ 9 := by exact_mod_cast digits (i + j)
      rw [← add_assoc]
      obtain ⟨lo, up⟩ := bounds (i + j + 1)
      rcases hi with hi | hi <;>
        linarith only [hi, ih, digit, lo, up, step (i + j), Nat.cast_nonneg (α := ℝ) (a (i + j))]
  have gap (i j : ℕ) : r i - r j < 1 := by
    by_contra! h
    have hi : r i = 1 := by linarith [(bounds i).2, (bounds j).1]
    have hj : r j = 0 := by linarith [(bounds i).2, (bounds j).1]
    have e := constant i (.inr hi) j
    rw [add_comm, constant j (.inl hj), hi, hj] at e
    norm_num at e
  have le (i j : ℕ) (e : r i = r j) : a i ≤ a j := by
    by_contra! h
    have d : (a j : ℝ) + 1 ≤ a i := by exact_mod_cast h
    linarith only [e, d, step i, step j, gap (j + 1) (i + 1)]
  have same (t : ℕ) : r (t + m) = r (t + n) := by
    induction t with
    | zero => simpa using eq
    | succ t ih =>
      have d := le_antisymm (le _ _ ih) (le _ _ ih.symm)
      rw [Nat.succ_add, Nat.succ_add]
      have h := step (t + m)
      rw [ih, d] at h
      linarith only [h, step (t + n)]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le lt.le
  exact ⟨m, k, by omega, fun t => le_antisymm (le _ _ (same t).symm) (le _ _ (same t))⟩

private noncomputable def prefixPoly (a : ℕ → ℕ) (n : ℕ) : ℤ[X] :=
  ∑ j ∈ range n, C (a j : ℤ) * X ^ (j + 1)

private lemma tail (a : ℕ → ℕ) (x y : ℝ)
    (hs : HasSum (fun j => (a j : ℝ) * x ^ (j + 1)) y) (n : ℕ) :
    y - (prefixPoly a n).eval₂ (Int.castRingHom ℝ) x =
      ∑' j, (a (j + n) : ℝ) * x ^ (j + n + 1) := by
  have h := hs.summable.sum_add_tsum_nat_add n
  rw [hs.tsum_eq] at h
  simp only [prefixPoly, eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_X_pow,
    Int.coe_castRingHom, Int.cast_natCast]
  exact sub_eq_iff_eq_add'.mpr h.symm

public theorem solution (f : ℝ → ℝ) (a : ℕ → ℕ) (digits : ∀ i, a i ≤ 9)
    (series : ∀ x : ℝ, |x| < 1 → HasSum (fun i => (a i : ℝ) * x ^ (i + 1)) (f x))
    (rat : ∃ q : ℚ, f (1 / 10) = q) :
    ∃ p q : ℤ[X], ∀ x : ℝ, |x| < 1 →
      q.eval₂ (Int.castRingHom ℝ) x ≠ 0 ∧
      f x = p.eval₂ (Int.castRingHom ℝ) x / q.eval₂ (Int.castRingHom ℝ) x := by
  obtain ⟨q, hq⟩ := rat
  obtain ⟨m, k, hk, period⟩ := periodic a digits q
    ((series (1 / 10) (by norm_num)).tsum_eq.trans hq)
  refine ⟨prefixPoly a (m + k) - X ^ k * prefixPoly a m, 1 - X ^ k, ?_⟩
  intro x hx
  have hp : x ^ k < 1 := lt_of_abs_lt (by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg x) hx hk.ne')
  simp only [eval₂_sub, eval₂_mul, eval₂_one, eval₂_X_pow]
  refine ⟨(sub_pos.mpr hp).ne', (eq_div_iff (sub_pos.mpr hp).ne').mpr ?_⟩
  have e : f x - (prefixPoly a (m + k)).eval₂ (Int.castRingHom ℝ) x =
      x ^ k * (f x - (prefixPoly a m).eval₂ (Int.castRingHom ℝ) x) := by
    rw [tail a x _ (series x hx), tail a x _ (series x hx), ← tsum_mul_left]
    apply tsum_congr
    intro i
    rw [period i, show i + (m + k) + 1 = k + (i + m + 1) by omega, pow_add]
    ring
  linarith only [e]

end Bariz.Turkey.TST1991.P3
