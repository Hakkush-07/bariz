module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey Mathematical Olympiad 2020, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2479380p20801886)

## Restatement

Find all polynomials $P$ with real coefficients for which there is a
sequence of integers $a_0,a_1,\ldots$ such that
$$
\lfloor P(x)\rfloor=a_{\lfloor x^2\rfloor}
$$
for every real $x$.

## Solution

**Answer.** All constant polynomials and
$$
P(x)=\frac{x^2+k}{m},\qquad k\in\mathbb Z,\quad m\in\mathbb Z_{>0}.
$$

Put $g(t)=P(\sqrt t)$ for $t\ge0$. On each interval $[n,n+1)$ the
values of $g$ have the same integer part, so $|g(t)-g(n)|<1$ there.
By continuity $|g(n+1)-g(n)|\le1$. Adding these bounds gives
$$
|P(x)|\le |P(0)|+\lfloor x^2\rfloor+1
$$
for $x\ge0$. Hence $P$ has degree at most two. Also $P(x)$ and $P(-x)$
have the same integer part, so $|P(x)-P(-x)|<1$ for every $x$.
This forces the linear coefficient to vanish.

Suppose $P(x)=ax^2+c$ with $a\ne0$. Now $g(t)=at+c$. If $a<0$,
take $t>0$ such that $g(t)$ is an integer. Then increasing $t$ slightly
decreases $\lfloor g(t)\rfloor$ without changing $\lfloor t\rfloor$,
a contradiction. Thus $a>0$.

Whenever $g(t)$ is an integer, $t$ must be an integer as well, since
otherwise $g(\lfloor t\rfloor)<g(t)$ and their integer parts differ.
Take an integer $r>c$ and write $g(u)=r$, $g(v)=r+1$. Then $u,v$ are
positive integers. Hence $m=v-u=1/a$ is a positive integer and
$mc=mr-u$ is an integer, giving the stated form.

Finally the constant polynomials clearly work. For the remaining ones,
$$
\left\lfloor\frac{x^2+k}{m}\right\rfloor
=\left\lfloor\frac{\lfloor x^2\rfloor+k}{m}\right\rfloor,
$$
so these work too. $\square$
-/

namespace Bariz.Turkey.MO2020.P5

open Polynomial Real Filter

@[expose] public def Valid (P : ℝ[X]) : Prop :=
  ∃ a : ℕ → ℤ, ∀ x : ℝ, ⌊P.eval x⌋ = a ⌊x ^ 2⌋₊

private lemma near {x y : ℝ} (h : ⌊x⌋ = ⌊y⌋) : |x - y| < 1 := by
  have a := Int.floor_le x
  have b := Int.lt_floor_add_one x
  rw [h] at a b
  exact abs_lt.mpr ⟨by linarith [Int.lt_floor_add_one y], by linarith [Int.floor_le y]⟩

/-- Continuity extends the bound on each half-open interval to its right endpoint. -/
private lemma growth (g : ℝ → ℝ) (cont : Continuous g)
    (same : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → ⌊u⌋₊ = ⌊v⌋₊ → ⌊g u⌋ = ⌊g v⌋)
    {t : ℝ} (ht : 0 ≤ t) : |g t| ≤ |g 0| + (⌊t⌋₊ : ℝ) + 1 := by
  have close (n : ℕ) (s : ℝ) (hs : s ∈ Set.Ico (n : ℝ) (n + 1)) : |g s - g n| ≤ 1 := by
    have pos : 0 ≤ s := (Nat.cast_nonneg n).trans hs.1
    apply (near (same s n pos (Nat.cast_nonneg _) ?_)).le
    rw [Nat.floor_natCast]
    exact (Nat.floor_eq_iff pos).mpr hs
  have step (n : ℕ) : |g (n + 1) - g n| ≤ 1 := by
    have closed : IsClosed {s | |g s - g n| ≤ 1} :=
      isClosed_le (cont.sub continuous_const).abs continuous_const
    have sub := closure_minimal (s := Set.Ico (n : ℝ) (n + 1)) (fun s => close n s) closed
    rw [closure_Ico (by linarith)] at sub
    exact sub ⟨by linarith, le_rfl⟩
  have bound (n : ℕ) : |g n| ≤ |g 0| + (n : ℝ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ]
      linarith [step n, abs_sub_abs_le_abs_sub (g (n + 1)) (g n)]
  have last := close ⌊t⌋₊ t ⟨Nat.floor_le ht, Nat.lt_floor_add_one _⟩
  linarith [bound ⌊t⌋₊, abs_sub_abs_le_abs_sub (g t) (g ⌊t⌋₊)]

private lemma agree {P : ℝ[X]} (h : Valid P) (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (e : ⌊u⌋₊ = ⌊v⌋₊) : ⌊P.eval √u⌋ = ⌊P.eval √v⌋ := by
  obtain ⟨a, ha⟩ := h
  rw [ha, ha, Real.sq_sqrt hu, Real.sq_sqrt hv, e]

private lemma degree_le_two {P : ℝ[X]} (h : Valid P) : P.natDegree ≤ 2 := by
  let Q : ℝ[X] := X ^ 2 + C (|P.eval 0| + 1)
  have deg : Q.degree ≤ ↑(2 : ℕ) :=
    (degree_add_le _ _).trans (max_le (degree_X_pow _).le (degree_C_le.trans (by norm_num)))
  apply natDegree_le_of_degree_le
  by_contra! high
  have small := (Q.isLittleO_atTop_of_degree_lt P (deg.trans_lt high)).bound
    (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨x, hx, le⟩ := ((eventually_ge_atTop (0 : ℝ)).and small).exists
  have b := growth (fun t => P.eval √t) (P.continuous.comp Real.continuous_sqrt)
    (agree h) (sq_nonneg x)
  rw [Real.sqrt_sq hx, Real.sqrt_zero] at b
  rw [Real.norm_eq_abs, Real.norm_eq_abs, show Q.eval x = x ^ 2 + (|P.eval 0| + 1) by
    simp [Q], abs_of_pos (by positivity : 0 < x ^ 2 + (|P.eval 0| + 1))] at le
  linarith [Nat.floor_le (sq_nonneg x), sq_nonneg x, abs_nonneg (P.eval 0)]

private lemma quadratic {P : ℝ[X]} (h : Valid P) :
    ∃ a c : ℝ, ∀ x : ℝ, P.eval x = a * x ^ 2 + c := by
  have deg := degree_le_two h
  have form (x : ℝ) : P.eval x = P.coeff 2 * x ^ 2 + P.coeff 1 * x + P.coeff 0 := by
    rw [eval_eq_sum_range' (show P.natDegree < 3 by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    ring
  have zero : P.coeff 1 = 0 := by
    by_contra ne
    obtain ⟨s, hs⟩ := h
    let x := (P.coeff 1)⁻¹
    have b := near (show ⌊P.eval x⌋ = ⌊P.eval (-x)⌋ by rw [hs, hs, neg_sq])
    rw [form, form] at b
    have e : P.coeff 1 * x = 1 := mul_inv_cancel₀ ne
    linarith [(abs_lt.mp b).2]
  exact ⟨P.coeff 2, P.coeff 0, fun x => by simp [form x, zero]⟩

private def Flat (a c : ℝ) : Prop :=
  ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → ⌊u⌋₊ = ⌊v⌋₊ → ⌊a * u + c⌋ = ⌊a * v + c⌋

/-- A negative slope would give a downward jump just after an integer value. -/
private lemma slope_nonneg {a c : ℝ} (h : Flat a c) : 0 ≤ a := by
  by_contra! neg
  let r := ⌊c⌋ - 1
  have small : (r : ℝ) < c := by
    unfold r
    push_cast
    linarith [Int.floor_le c]
  let t := ((r : ℝ) - c) / a
  have ht : 0 < t := div_pos_of_neg_of_neg (sub_neg.mpr small) neg
  have e : a * t + c = r := by
    unfold t
    rw [mul_div_cancel₀ _ neg.ne, sub_add_cancel]
  obtain ⟨s, ts, lt⟩ := exists_between (Nat.lt_floor_add_one t)
  have pos := ht.trans ts
  have same : ⌊s⌋₊ = ⌊t⌋₊ :=
    (Nat.floor_eq_iff pos.le).mpr ⟨(Nat.floor_le ht.le).trans ts.le, lt⟩
  have eq := h s t pos.le ht.le same
  rw [e, Int.floor_intCast] at eq
  have lower := (Int.floor_eq_iff.mp eq).1
  linarith [mul_lt_mul_of_neg_left ts neg]

private lemma preimage {a c : ℝ} (h : Flat a c) (pos : 0 < a) (r : ℤ) (hr : c < r) :
    ∃ n : ℕ, a * n + c = r := by
  let t := ((r : ℝ) - c) / a
  have ht : 0 < t := div_pos (sub_pos.mpr hr) pos
  have e : a * t + c = r := by
    unfold t
    rw [mul_div_cancel₀ _ pos.ne', sub_add_cancel]
  have eq := h ⌊t⌋₊ t (Nat.cast_nonneg _) ht.le (Nat.floor_natCast _)
  rw [e, Int.floor_intCast] at eq
  refine ⟨⌊t⌋₊, le_antisymm ?_ (Int.floor_eq_iff.mp eq).1⟩
  linarith [mul_le_mul_of_nonneg_left (Nat.floor_le ht.le) pos.le]

private lemma affine {a c : ℝ} (h : Flat a c) (ne : a ≠ 0) :
    ∃ m : ℕ, 0 < m ∧ ∃ k : ℤ, ∀ x : ℝ, a * x + c = (x + k) / m := by
  have pos := lt_of_le_of_ne (slope_nonneg h) ne.symm
  let r := ⌊c⌋ + 1
  have big : c < (r : ℝ) := by simp [r]
  obtain ⟨u, hu⟩ := preimage h pos r big
  obtain ⟨v, hv⟩ := preimage h pos (r + 1) (by push_cast; linarith)
  push_cast at hv
  have lt : u < v := by
    by_contra! ge
    have e : (v : ℝ) ≤ u := by exact_mod_cast ge
    linarith [mul_le_mul_of_nonneg_left e pos.le]
  let m := v - u
  have hm : 0 < m := Nat.sub_pos_of_lt lt
  have unit : a * m = 1 := by
    rw [show (m : ℝ) = v - (u : ℝ) from Nat.cast_sub lt.le]
    linarith
  refine ⟨m, hm, (m : ℤ) * r - u, ?_⟩
  intro x
  rw [eq_div_iff (by positivity)]
  push_cast
  linear_combination (x - u) * unit + m * hu

public theorem solution (P : ℝ[X]) :
    Valid P ↔ (∃ c, P = C c) ∨
      ∃ m : ℕ, 0 < m ∧ ∃ k : ℤ, P = (X ^ 2 + C (k : ℝ)) * C (m : ℝ)⁻¹ := by
  constructor
  · intro h
    obtain ⟨a, c, form⟩ := quadratic h
    by_cases zero : a = 0
    · exact Or.inl ⟨c, Polynomial.funext (fun t => by simp [form, zero])⟩
    have flat : Flat a c := by
      intro u v hu hv e
      have eq := agree h u v hu hv e
      rwa [form, form, Real.sq_sqrt hu, Real.sq_sqrt hv] at eq
    obtain ⟨m, hm, k, eq⟩ := affine flat zero
    refine Or.inr ⟨m, hm, k, Polynomial.funext ?_⟩
    intro x
    simp [form, eq, div_eq_mul_inv]
  · rintro (⟨c, rfl⟩ | ⟨m, _, k, rfl⟩)
    · exact ⟨fun _ => ⌊c⌋, fun _ => by simp⟩
    · refine ⟨fun n => ((n : ℤ) + k) / m, ?_⟩
      intro x
      rw [eval_mul, eval_add, eval_pow, eval_X, eval_C, eval_C, ← div_eq_mul_inv,
        Int.floor_div_natCast, Int.floor_add_intCast, ← Int.natCast_floor_eq_floor (sq_nonneg x)]

end Bariz.Turkey.MO2020.P5
