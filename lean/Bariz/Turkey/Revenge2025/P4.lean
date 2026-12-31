module

public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey Olympic Revenge 2025, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3635508p35695166)

## Restatement

Find all functions $f:\mathbb R^+\to\mathbb R^+$ satisfying
$$
f(x+yf(x))+f(x^2)=xf(x+1)+f(xy)
$$
for all positive real numbers $x,y$.

Proposed by swynca and bin_sherlo

## Solution

**Answer.** $f(x)=x$, which clearly works.

Replacing $y$ by $t/x$, we get
$$
f(L_x(t))=f(t)+d_x,\qquad
L_x(t)=x+\frac{f(x)}x t,\qquad d_x=xf(x+1)-f(x^2).
$$
Note that if $f(x)<x$, then $L_x$ has a positive fixed point, so $d_x=0$.

**Claim.** $f$ has no positive period.

Suppose $p>0$ is a period. Take a positive multiple $x$ of $p$ with $x>f(p)$.
Then $f(x)=f(p)<x$, so
$$
f(t)=f\left(x+\frac{f(p)}x t\right)=f\left(\frac{f(p)}x t\right).
$$
Using this for $(x,t)$ and $(nx,nt)$ gives $f(nt)=f(t)$ for all positive
integers $n$. In particular $f(n)=f(1)$. But now for any integer
$n>\max\{1,f(1)\}$ we have $d_n=0$ and $d_n=(n-1)f(1)>0$, a contradiction.

It follows that $L_x$ and $L_y$ commute. Indeed, applying them in either order
increases the value of $f$ by $d_x+d_y$. The two compositions have the same
slope, so if their constant terms differ, the difference in absolute value
is a period on some ray. This is impossible as well. If $p$ is a period
beyond $a$, taking $z>a$ and applying the equation at $L_z(t)$ gives
the period $pz/f(z)$ on all of $\mathbb R^+$.

Comparing the constant terms for $y=1$, we get
$$
x+\frac{f(x)}x=1+xf(1),\qquad f(x)=x+(f(1)-1)x^2.
$$
Positivity gives $f(1)\ge1$, so $f$ is strictly increasing. Finally $(x,y)=(1,1)$
gives $f(1+f(1))=f(2)$, whence $f(1)=1$. $\square$
-/

namespace Bariz.Turkey.Revenge2025.P4

/-- The function is restricted to positive arguments throughout. -/
@[expose] public def Satisfies (f : ℝ → ℝ) : Prop :=
  (∀ x, 0 < x → 0 < f x) ∧
  ∀ x y, 0 < x → 0 < y → f (x + y * f x) + f (x ^ 2) = x * f (x + 1) + f (x * y)

variable {f : ℝ → ℝ} (h : Satisfies f)
include h

private lemma affine {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    f (x + f x / x * t) = f t + (x * f (x + 1) - f (x ^ 2)) := by
  have e := h.2 x (t / x) hx (div_pos ht hx)
  rw [mul_div_cancel₀ _ hx.ne', show t / x * f x = f x / x * t by ring] at e
  linarith

private lemma fixed_point {x : ℝ} (hx : 0 < x) (lt : f x < x) :
    x * f (x + 1) = f (x ^ 2) := by
  have hk : 0 < 1 - f x / x := sub_pos.mpr ((div_lt_one hx).mpr lt)
  have e := affine h hx (div_pos hx hk)
  rw [show x + f x / x * (x / (1 - f x / x)) = x / (1 - f x / x) by
    field_simp
    ring] at e
  linarith

private lemma no_period {p : ℝ} (hp : 0 < p) (period : ∀ t, 0 < t → f (t + p) = f t) :
    False := by
  have shift (t : ℝ) (ht : 0 < t) (k : ℕ) : f (t + k * p) = f t := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, period _ (by positivity), ih]
  have mult (k : ℕ) (hk : 0 < k) : f (k * p) = f p := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [Nat.cast_succ, add_mul, one_mul, add_comm, shift p hp]
  have collapse (k : ℕ) (hk : f p < k * p) (t : ℝ) (ht : 0 < t) :
      f (f p / (k * p) * t) = f t := by
    have hkp := lt_trans (h.1 p hp) hk
    have hk0 : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hkp)
    have e := affine h hkp ht
    rw [fixed_point h hkp (by rw [mult k hk0]; exact hk), sub_self, add_zero, mult k hk0,
      add_comm, shift _ (mul_pos (div_pos (h.1 p hp) hkp) ht)] at e
    exact e
  obtain ⟨k, hk⟩ := exists_nat_gt (f p / p)
  have big := (div_lt_iff₀ hp).mp hk
  have const (n : ℕ) (hn : 0 < n) : f n = f 1 := by
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have larger : f p < (↑(n * k) : ℝ) * p := by
      rw [Nat.cast_mul, mul_assoc]
      exact lt_of_lt_of_le big (le_mul_of_one_le_left ((h.1 p hp).trans big).le hn')
    rw [← collapse _ larger n (by linarith), ← collapse _ big 1 one_pos]
    congr 1
    have hp' : 0 < (n : ℝ) := by positivity
    have hk' := (h.1 p hp).trans big
    rw [Nat.cast_mul, mul_assoc]
    field_simp
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 (f 1))
  obtain ⟨gt, lt⟩ := max_lt_iff.mp hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have pos : 0 < n := by exact_mod_cast hn0
  have e := fixed_point h hn0 (by rw [const n pos]; exact lt)
  rw [← Nat.cast_add_one, ← Nat.cast_pow, const (n + 1) (by omega),
    const (n ^ 2) (by positivity)] at e
  exact (ne_of_gt (lt_mul_of_one_lt_left (h.1 1 one_pos) gt)) e

private lemma no_tail_period {a b k : ℝ} (ha : 0 < a) (hk : 0 < k)
    (lt : a < b) (same : ∀ t, 0 < t → f (a + k * t) = f (b + k * t)) : False := by
  let p := (b - a) / (f a / a)
  have hd := div_pos (h.1 a ha) ha
  have hp : 0 < p := div_pos (sub_pos.mpr lt) hd
  apply no_period h hp
  intro t ht
  have e := same _ (div_pos (mul_pos hd ht) hk)
  rw [mul_div_cancel₀ _ hk.ne',
    show b + f a / a * t = a + f a / a * (t + p) by
      unfold p
      rw [mul_add, mul_div_cancel₀ _ hd.ne']
      ring,
    affine h ha ht, affine h ha (add_pos ht hp)] at e
  exact add_right_cancel e.symm

private lemma quadratic {x : ℝ} (hx : 0 < x) : f x = x + (f 1 - 1) * x ^ 2 := by
  have hx' := div_pos (h.1 x hx) hx
  have hy' := h.1 1 one_pos
  have hk := mul_pos hx' hy'
  have one {t : ℝ} (ht : 0 < t) :
      f (1 + f 1 * t) = f t + (1 * f (1 + 1) - f (1 ^ 2)) := by
    simpa only [div_one] using affine h one_pos ht
  have same (t : ℝ) (ht : 0 < t) :
      f (x + f x / x + f x / x * f 1 * t) =
      f (1 + f 1 * x + f x / x * f 1 * t) := by
    rw [show x + f x / x + f x / x * f 1 * t = x + f x / x * (1 + f 1 * t) by ring,
        show 1 + f 1 * x + f x / x * f 1 * t = 1 + f 1 * (x + f x / x * t) by ring,
        affine h hx (by positivity), one ht, one (by positivity), affine h hx ht,
        add_right_comm]
  have eq : x + f x / x = 1 + f 1 * x := by
    rcases lt_trichotomy (x + f x / x) (1 + f 1 * x) with lt | he | gt
    · exact (no_tail_period h (add_pos hx hx') hk lt same).elim
    · exact he
    · exact (no_tail_period h (by positivity) hk gt (fun t ht => (same t ht).symm)).elim
  field_simp at eq
  linarith

omit h in
public theorem solution (f : ℝ → ℝ) :
    Satisfies f ↔ ∀ x, 0 < x → f x = x := by
  constructor
  · intro hf
    have h1 := hf.1 1 one_pos
    have ge : 1 ≤ f 1 := by
      by_contra! lt
      have pos := div_pos one_pos (sub_pos.mpr lt)
      have e := hf.1 _ pos
      rw [quadratic hf pos,
        show 1 / (1 - f 1) + (f 1 - 1) * (1 / (1 - f 1)) ^ 2 = 0 by
          have : 0 < 1 - f 1 := sub_pos.mpr lt
          field_simp
          ring] at e
      exact lt_irrefl _ e
    have e := hf.2 1 1 one_pos one_pos
    rw [one_mul, one_pow, one_mul, one_mul, quadratic hf (add_pos one_pos h1),
      quadratic hf (add_pos one_pos one_pos)] at e
    have z : (f 1 - 1) * (1 + (f 1 - 1) * (f 1 + 3)) = 0 := by linarith
    have nz : 0 < 1 + (f 1 - 1) * (f 1 + 3) :=
      add_pos_of_pos_of_nonneg one_pos (mul_nonneg (sub_nonneg.mpr ge) (by linarith))
    intro x hx
    rw [quadratic hf hx, (mul_eq_zero.mp z).resolve_right nz.ne', zero_mul, add_zero]
  · intro id
    refine ⟨fun x hx => by rwa [id x hx], fun x y hx hy => ?_⟩
    rw [id x hx, id _ (by positivity), id _ (by positivity), id _ (by positivity),
      id _ (by positivity)]
    ring

end Bariz.Turkey.Revenge2025.P4
