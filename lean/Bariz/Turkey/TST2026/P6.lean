module

public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2026, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3804651p37636645)

## Restatement

Find all functions $f:\mathbb R_{>0}\to\mathbb R_{>0}$ satisfying
$$f(x+yf(x))=f(f(x))f(x^2+y)\qquad(x,y>0).$$

## Solution

**Answer.** $f(x)=1$ or $f(x)=1/x$.

Write $b_x=x-x^2f(x)$ and $T_x(t)=f(x)t+b_x$. The equation says that
$f(T_x(t))=f(f(x))f(t)$ for $t>x^2$. Interchanging $T_x,T_z$ shows that
$b_x(1-f(z))-b_z(1-f(x))$ is a period on a tail of the positive axis.

**Case 1.** Suppose that some $p>0$ is such a period. For every sufficiently
large $x$, the equations at $x$ and $x+p$ show that $(x+p)^2-x^2$ is
also a period on a tail. Differences of these periods give every real
number. Shifting two large arguments together by multiples of $p$ until
their difference is a period shows that $f$ is constant on a tail.

It follows that $f(f(x))=1$ for all $x$. Whenever $0<x<1$ and $f(x)\ge1$,
$T_x$ increases every argument above $x^2$ by at least $x-x^2$ without
changing its value under $f$. Thus $f$ is constant above $x^2$. If $f\ge1$
we can take arbitrarily small $x$. Otherwise some $y$ in the image lies
below one, and $f(y)=1$. The same argument first gives $f=1$ above $y^2$,
then applies successively to $y,yr,yr^2,\ldots$ for $r=(1+y)/2$.
Either way $f=1$ everywhere.

**Case 2.** Suppose there is no positive period on a tail. Then the affine maps
commute. Put
$a=f(2)$, $d=1-a$, $b=2-4a$. Commuting with $T_2$ gives
$$(x^2d-b)f(x)=xd-b.$$
Here $d=0$ would force $f=1$. Substitute the displayed identity into the
original equation at $x=2$ and clear denominators. The cubic coefficient
in $y$ gives $af(a)=1$. The identity at $a$ now gives $bd=0$, so $b=0$
and $f(x)=1/x$. Both answers work by substitution. $\square$
-/

open Filter

namespace Bariz.Turkey.TST2026.P6

/-- Values outside the positive reals play no role. -/
public structure Valid (f : ℝ → ℝ) : Prop where
  pos : ∀ x, 0 < x → 0 < f x
  eq : ∀ x y, 0 < x → 0 < y → f (x + y * f x) = f (f x) * f (x ^ 2 + y)

variable {f : ℝ → ℝ} {p q x t : ℝ}

def shift (f : ℝ → ℝ) (x : ℝ) := x - x ^ 2 * f x
def affine (f : ℝ → ℝ) (x t : ℝ) := f x * t + shift f x

def Period (f : ℝ → ℝ) (p : ℝ) := ∀ᶠ t in atTop, f (t + p) = f t

lemma translate (p : ℝ) : Tendsto (fun t : ℝ => t + p) atTop atTop :=
  tendsto_atTop_add_const_right _ _ tendsto_id

lemma grows (h : Valid f) (hx : 0 < x) : Tendsto (affine f x) atTop atTop :=
  tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop (h.pos x hx))

lemma rule (h : Valid f) (hx : 0 < x) (ht : x ^ 2 < t) :
    f (affine f x t) = f (f x) * f t := by
  have e := h.eq x (t - x ^ 2) hx (sub_pos.mpr ht)
  rw [add_sub_cancel] at e
  rw [show affine f x t = x + (t - x ^ 2) * f x by unfold affine shift; ring, e]

lemma period_sub (hp : Period f p) (hq : Period f q) : Period f (p - q) := by
  unfold Period at *
  filter_upwards [(translate (-q)).eventually hp, (translate (-q)).eventually hq] with t a b
  rw [add_assoc, neg_add_cancel, add_zero] at b
  rw [show t + (p - q) = t + -q + p by ring, a, ← b]

/-- Interchanging two affine maps changes their composition by a translation. -/
lemma commutator (h : Valid f) (hx : 0 < x) (hz : 0 < q) :
    Period f (shift f x * (1 - f q) - shift f q * (1 - f x)) := by
  let g (t : ℝ) := ((t - shift f q) / f q - shift f x) / f x
  have large : Tendsto g atTop atTop := by
    unfold g
    simp only [sub_eq_add_neg]
    exact (tendsto_atTop_add_const_right _ _
      ((translate _).atTop_div_const (h.pos q hz))).atTop_div_const (h.pos x hx)
  have eq (t : ℝ) : affine f q (affine f x (g t)) = t := by
    unfold affine g
    have := (h.pos q hz).ne'
    have := (h.pos x hx).ne'
    field_simp
    ring
  unfold Period
  filter_upwards [large.eventually (eventually_gt_atTop (x ^ 2)),
    large.eventually (eventually_gt_atTop (q ^ 2)),
    ((grows h hx).comp large).eventually (eventually_gt_atTop (q ^ 2)),
    ((grows h hz).comp large).eventually (eventually_gt_atTop (x ^ 2))] with t tx tq ux uq
  have flip : t + (shift f x * (1 - f q) - shift f q * (1 - f x)) =
      affine f x (affine f q (g t)) := by
    linear_combination (norm := (unfold affine; ring)) -(eq t)
  simp only [Function.comp_apply] at ux uq
  rw [flip, rule h hx uq, rule h hz tq, mul_left_comm, ← rule h hx tx, ← rule h hz ux, eq]

/-- A period p on a tail gives the period (x+p)²-x² for every large x. -/
lemma many_periods (h : Valid f) (hp : Period f p) (pos : 0 < p) :
    ∀ᶠ x in atTop, Period f ((x + p) ^ 2 - x ^ 2) := by
  unfold Period at *
  filter_upwards [hp, eventually_gt_atTop 0] with x eq hx
  let d := (x + p) ^ 2 - x ^ 2
  filter_upwards [(grows h hx).eventually hp, eventually_gt_atTop (x ^ 2)] with t e ht
  have id : affine f (x + p) (t + d) = affine f x t + p := by
    unfold affine shift d
    rw [eq]
    ring
  apply mul_left_cancel₀ (h.pos _ (h.pos x hx)).ne'
  rw [← rule h hx ht, ← e, ← id, rule h (by linarith : 0 < x + p) (by unfold d; linarith), eq]

lemma every_period (h : Valid f) (hp : Period f p) (pos : 0 < p) (q : ℝ) :
    Period f q := by
  have many := many_periods h hp pos
  let d := q / (2 * p)
  obtain ⟨x, e, e'⟩ := (many.and ((translate d).eventually many)).exists
  have eq := period_sub e' e
  rw [show (x + d + p) ^ 2 - (x + d) ^ 2 - ((x + p) ^ 2 - x ^ 2) = q by
    unfold d; field_simp; ring] at eq
  exact eq

/-- Move both arguments by the original positive period as far as needed
for their difference to be a period. -/
lemma constant_tail (h : Valid f) (hp : Period f p) (pos : 0 < p) :
    ∃ c : ℝ, ∀ᶠ t in atTop, f t = c := by
  obtain ⟨a, ha⟩ := eventually_atTop.mp hp
  have step (x) (hx : a ≤ x) (n : ℕ) : f (x + n * p) = f x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, ha _ (by
        exact hx.trans (le_add_of_nonneg_right (by positivity))), ih]
  refine ⟨f a, eventually_atTop.mpr ⟨a, fun t ht => ?_⟩⟩
  obtain ⟨b, hb⟩ := eventually_atTop.mp (every_period h hp pos (t - a))
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / p)
  rw [div_lt_iff₀ pos] at hn
  have eq := hb (a + n * p) (by linarith)
  rwa [show a + n * p + (t - a) = t + n * p by ring, step _ ht, step _ le_rfl] at eq

variable {c : ℝ}

lemma multiplier (h : Valid f) (tail : ∀ᶠ t in atTop, f t = c) (hx : 0 < x) :
    f (f x) = 1 := by
  obtain ⟨t, ht, e, u⟩ := ((eventually_gt_atTop (x ^ 2)).and
    (tail.and ((grows h hx).eventually tail))).exists
  have pos := h.pos t (lt_of_le_of_lt (sq_nonneg x) ht)
  rw [rule h hx ht, e] at u
  rw [e] at pos
  exact mul_right_cancel₀ pos.ne' (u.trans (one_mul c).symm)

/-- Once the tail is constant, if 0 < x < 1 and f(x) ≥ 1, iterating the
affine map sends every argument above x² into that tail. -/
lemma lift_tail (h : Valid f) (tail : ∀ᶠ t in atTop, f t = c)
    (hx : 0 < x) (small : x < 1) (le : 1 ≤ f x) (ht : x ^ 2 < t) : f t = c := by
  have gap : 0 < x - x ^ 2 := by nlinarith
  have step (n : ℕ) : ∃ u, t + n * (x - x ^ 2) ≤ u ∧ f u = f t := by
    induction n with
    | zero => exact ⟨t, by simp, rfl⟩
    | succ n ih =>
      obtain ⟨u, hu, e⟩ := ih
      have lt : x ^ 2 < u := ht.trans_le ((le_add_of_nonneg_right
        (mul_nonneg (Nat.cast_nonneg n) gap.le)).trans hu)
      refine ⟨affine f x u, ?_, ?_⟩
      · unfold affine shift
        rw [Nat.cast_succ]
        nlinarith [mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr lt.le)]
      · rw [rule h hx lt, multiplier h tail hx, one_mul, e]
  obtain ⟨b, hb⟩ := eventually_atTop.mp tail
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - t) / (x - x ^ 2))
  rw [div_lt_iff₀ gap] at hn
  obtain ⟨u, hu, e⟩ := step n
  exact e.symm.trans (hb u (by linarith))

lemma periodic_case (h : Valid f) (hp : Period f p) (pos : 0 < p) :
    ∀ t, 0 < t → f t = 1 := by
  obtain ⟨c, tail⟩ := constant_tail h hp pos
  have constant (t : ℝ) (ht : 0 < t) : f t = c := by
    by_cases all : ∀ x, 0 < x → 1 ≤ f x
    · let x := min (t / 2) (1 / 2)
      have hx : 0 < x := lt_min (by linarith) (by norm_num)
      have sm : x < 1 := (min_le_right _ _).trans_lt (by norm_num)
      have le : x ≤ t / 2 := min_le_left _ _
      exact lift_tail h tail hx sm (all _ hx) (by nlinarith)
    push Not at all
    obtain ⟨x, hx, small⟩ := all
    let y := f x
    have hy : 0 < y := h.pos x hx
    have sy : y < 1 := small
    have fy : f y = 1 := multiplier h tail hx
    have one : c = 1 := (lift_tail h tail hy sy fy.ge (by nlinarith : y ^ 2 < y)).symm.trans fy
    let r := (1 + y) / 2
    have yr : y < r := by unfold r; linarith
    have pr := hy.trans yr
    have sr : r < 1 := by unfold r; linarith
    have down (n : ℕ) : 0 < y * r ^ n ∧ y * r ^ n ≤ y ∧ f (y * r ^ n) = 1 := by
      induction n with
      | zero => simpa using And.intro hy fy
      | succ n ih =>
        obtain ⟨pz, le, e⟩ := ih
        rw [pow_succ, ← mul_assoc]
        exact ⟨mul_pos pz pr, (mul_le_of_le_one_right pz.le sr.le).trans le,
          (lift_tail h tail pz (le.trans_lt sy) e.ge
            (by rw [sq]; exact mul_lt_mul_of_pos_left (le.trans_lt yr) pz)).trans one⟩
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one ht sr
    obtain ⟨pz, le, e⟩ := down n
    have lt := le.trans_lt sy
    have low := (mul_le_of_le_one_left (pow_nonneg pr.le n) sy.le).trans_lt hn
    exact lift_tail h tail pz lt e.ge (by nlinarith)
  intro t ht
  exact (constant t ht).trans ((constant _ (h.pos t ht)).symm.trans (multiplier h tail ht))

/-- The third finite difference of this cubic identity isolates its
leading coefficient. -/
lemma cubic (a b c d : ℝ) (ha : 0 < a) (hd : d ≠ 0)
    (eq : ∀ y : ℝ, 0 < y →
      ((2 + y * a) * d - b) * ((4 + y) ^ 2 * d - b) =
      ((4 + y) * d - b) * ((2 + y * a) ^ 2 * d - b) * c) :
    a * c = 1 := by
  apply mul_left_cancel₀ (show 6 * a * d ^ 2 ≠ 0 by positivity)
  linear_combination eq 1 (by norm_num) - 3 * eq 2 (by norm_num) +
    3 * eq 3 (by norm_num) - eq 4 (by norm_num)

lemma commuting (h : Valid f) (none : ∀ p, 0 < p → ¬Period f p) :
    ∀ x, 0 < x → f x = x⁻¹ := by
  let a := f 2
  let b := shift f 2
  let d := 1 - a
  have ha : 0 < a := h.pos _ (by norm_num)
  have law (x) (hx : 0 < x) : (x ^ 2 * d - b) * f x = x * d - b := by
    have eq : b * (1 - f x) - shift f x * d = 0 := by
      rcases lt_trichotomy (b * (1 - f x)) (shift f x * d) with lt | e | gt
      · exact (none _ (sub_pos.mpr lt) (commutator h hx (by norm_num : (0 : ℝ) < 2))).elim
      · exact sub_eq_zero.mpr e
      · exact (none _ (sub_pos.mpr gt) (commutator h (by norm_num : (0 : ℝ) < 2) hx)).elim
    change b * (1 - f x) - (x - x ^ 2 * f x) * d = 0 at eq
    linear_combination eq
  have hd : d ≠ 0 := by
    intro z
    have e : a = 1 := (sub_eq_zero.mp z).symm
    have hb : b = -2 := by change 2 - 2 ^ 2 * a = -2; rw [e]; norm_num
    have all (x) (hx : 0 < x) : f x = 1 := by
      have g := law x hx
      rw [z, hb] at g
      linarith
    apply none 1 (by norm_num)
    unfold Period
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [all t ht, all _ (by linarith)]
  have unit : a * f a = 1 := by
    apply cubic a b (f a) d ha hd
    intro y hy
    have e := h.eq 2 y (by norm_num) hy
    change f (2 + y * a) = f a * f (2 ^ 2 + y) at e
    rw [show (2 : ℝ) ^ 2 = 4 by norm_num] at e
    rw [← law _ (by positivity : 0 < 2 + y * a), ← law _ (by linarith : 0 < 4 + y), e]
    ring
  have zero : b = 0 := by
    apply mul_left_cancel₀ hd
    change (1 - a) * b = (1 - a) * 0
    linear_combination (a ^ 2 * d - b) * unit - a * law a ha
  intro x hx
  have eq := law x hx
  rw [zero, sub_zero, sub_zero] at eq
  apply mul_left_cancel₀ (show x ^ 2 * d ≠ 0 by positivity)
  rw [eq]
  field_simp

public theorem solution (f : ℝ → ℝ) :
    Valid f ↔ (∀ x, 0 < x → f x = 1) ∨ (∀ x, 0 < x → f x = x⁻¹) := by
  constructor
  · intro h
    by_cases hp : ∃ p, 0 < p ∧ Period f p
    · obtain ⟨p, pos, e⟩ := hp
      exact .inl (periodic_case h e pos)
    push Not at hp
    exact .inr (commuting h hp)
  rintro (h | h)
  · refine ⟨fun x hx => by rw [h x hx]; norm_num, ?_⟩
    intro x y hx hy
    rw [h x hx, h 1 (by norm_num), h _ (by positivity), h _ (by positivity), one_mul]
  · refine ⟨fun x hx => by rw [h x hx]; positivity, ?_⟩
    intro x y hx hy
    rw [h x hx, h (x⁻¹) (by positivity), h _ (by positivity), h _ (by positivity), inv_inv]
    field_simp

end Bariz.Turkey.TST2026.P6
