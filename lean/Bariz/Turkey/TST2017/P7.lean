module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# Turkey Team Selection Test 2017, Problem 7

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1423592p8011144)

## Restatement

For each real number $a$, determine the number of functions
$f:\mathbb R\to\mathbb R$ satisfying
$$
f(xy+f(y))=yf(x)+a
$$
for all real numbers $x,y$.

## Solution

**Answer.** There are three functions for $0<a<4/27$, two for $a=0$ or
$a=4/27$, and one otherwise.

Put $b=f(0)$. Taking $x=0$ gives $f(f(y))=by+a$.

Unless $f$ is identically zero, we can fix $x$ with $f(x)\ne0$ and let
$y$ vary in the given equation. This shows that $f$ is surjective.
Thus $f(f(y))$ takes all real values, so $b\ne0$ and $f$ is also injective.
Choose $c$ with $f(c)=0$. Then
$$
f(cy+f(y))=a=f(b),
$$
so $f(y)=b-cy$. The zero function is also of this form.

Substituting $f(x)=tx+b$ gives $b=t^2$ and $a=t^2(t+1)$. Conversely,
each such $t$ gives a solution, and different slopes give different functions.

It remains to count the real roots of $g(t)=a$, where $g(t)=t^2(t+1)$.
Since $g'(t)=t(3t+2)$, the cubic increases up to $-2/3$, decreases from
$-2/3$ to $0$, and then increases again. Its local maximum and minimum
are $4/27$ and $0$, respectively, giving the counts above. $\square$

## Formalization

We count the roots algebraically. If $g(x)=g(y)$ with $x\ne y$, then
$(2y+x+1)^2=(x+1)(1-3x)$, so $-1\le x\le1/3$. This forces
$0\le g(x)\le4/27$. For an intermediate value of $a$, we locate three
roots by continuity and show that their sum must be $-1$, ruling out a fourth.
-/

namespace Bariz.Turkey.TST2017.P7

@[expose] public def Solves (a : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ x y, f (x * y + f y) = y * f x + a

@[expose] public noncomputable def line (t x : ℝ) : ℝ := t * x + t ^ 2

@[expose] public noncomputable def cubic (t : ℝ) : ℝ := t ^ 2 * (t + 1)

private lemma affine {a : ℝ} {f : ℝ → ℝ} (h : Solves a f) :
    ∃ t, ∀ x, f x = t * x + f 0 := by
  by_cases zero : ∀ x, f x = 0
  · exact ⟨0, fun x => by simp [zero]⟩
  obtain ⟨u, hu⟩ := not_forall.mp zero
  have onto : Function.Surjective f := by
    intro r
    let y := (r - a) / f u
    refine ⟨u * y + f y, ?_⟩
    rw [h, show y * f u = r - a from div_mul_cancel₀ _ hu, sub_add_cancel]
  have twice (y : ℝ) : f (f y) = y * f 0 + a := by simpa using h 0 y
  have hb : f 0 ≠ 0 := by
    obtain ⟨v, hv⟩ := onto (a + 1)
    obtain ⟨w, rfl⟩ := onto v
    intro e
    rw [twice, e] at hv
    linarith
  have inj : Function.Injective f := by
    intro x y e
    have eq := congrArg f e
    rw [twice, twice] at eq
    exact mul_right_cancel₀ hb (add_right_cancel eq)
  obtain ⟨c, hc⟩ := onto 0
  refine ⟨-c, fun x => ?_⟩
  have hx : c * x + f x = f 0 := by
    apply inj
    rw [h, hc, twice]
    ring
  linarith

public theorem classification (a : ℝ) (f : ℝ → ℝ) :
    Solves a f ↔ ∃ t, cubic t = a ∧ line t = f := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := affine h
    have atZero := h 0 0
    have atOne := h 0 1
    rw [zero_mul, zero_add, ht (f 0), zero_mul, zero_add] at atZero
    rw [zero_mul, zero_add, ht (f 1), ht 1] at atOne
    have intercept : f 0 = t ^ 2 := by linarith
    refine ⟨t, ?_, ?_⟩
    · rw [intercept] at atZero
      unfold cubic
      linarith
    · funext x
      rw [ht x, intercept]
      rfl
  · rintro ⟨t, rfl, rfl⟩ x y
    unfold line cubic
    ring

private lemma line_injective : Function.Injective line := by
  intro s t h
  have a := congrFun h 0
  have b := congrFun h 1
  unfold line at a b
  linarith

private lemma reduce (a : ℝ) :
    {f | Solves a f}.ncard = {t | cubic t = a}.ncard := by
  have eq : {f | Solves a f} = line '' {t | cubic t = a} := by
    ext f
    exact classification a f
  rw [eq, Set.ncard_image_of_injective _ line_injective]

private lemma continuous_cubic : Continuous cubic :=
  (continuous_id.pow 2).mul (continuous_id.add continuous_const)

private lemma root (a : ℝ) : ∃ t, cubic t = a := by
  rcases le_total a 0 with neg | pos
  · have left : cubic (a - 1) ≤ a := by
      have sq : 1 ≤ (a - 1) ^ 2 := by nlinarith [sq_nonneg a]
      unfold cubic
      rw [sub_add_cancel]
      simpa using mul_le_mul_of_nonpos_right sq neg
    obtain ⟨t, _, ht⟩ := intermediate_value_Icc (show a - 1 ≤ 0 by linarith)
      continuous_cubic.continuousOn (show a ∈ Set.Icc _ _ from ⟨left, by simpa [cubic] using neg⟩)
    exact ⟨t, ht⟩
  · have right : a ≤ cubic (a + 1) := by
      have sq : 1 ≤ (a + 1) ^ 2 := by nlinarith [sq_nonneg a]
      unfold cubic
      have h := mul_le_mul_of_nonneg_right sq (show 0 ≤ a + 1 + 1 by linarith)
      linarith
    obtain ⟨t, _, ht⟩ := intermediate_value_Icc (show 0 ≤ a + 1 by linarith)
      continuous_cubic.continuousOn (show a ∈ Set.Icc _ _ from ⟨by simpa [cubic] using pos, right⟩)
    exact ⟨t, ht⟩

private lemma factor {x y : ℝ} (h : cubic x = cubic y) (ne : x ≠ y) :
    x ^ 2 + x * y + y ^ 2 + x + y = 0 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
  unfold cubic at h
  linarith

private lemma peak (x : ℝ) :
    cubic x - 4 / 27 = (x + 2 / 3) ^ 2 * (x - 1 / 3) := by
  unfold cubic
  ring

/-- Distinct roots force the level to lie between the two critical values. -/
private lemma between {x y : ℝ} (h : cubic x = cubic y) (ne : x ≠ y) :
    0 ≤ cubic x ∧ cubic x ≤ 4 / 27 := by
  have disc : (2 * y + x + 1) ^ 2 = (x + 1) * (1 - 3 * x) := by
    linarith [factor h ne]
  have lo : -1 ≤ x := by
    by_contra! lt
    have := mul_neg_of_neg_of_pos (show x + 1 < 0 by linarith)
      (show 0 < 1 - 3 * x by linarith)
    linarith [sq_nonneg (2 * y + x + 1)]
  have hi : x ≤ 1 / 3 := by
    by_contra! lt
    have := mul_neg_of_pos_of_neg (show 0 < x + 1 by linarith)
      (show 1 - 3 * x < 0 by linarith)
    linarith [sq_nonneg (2 * y + x + 1)]
  refine ⟨mul_nonneg (sq_nonneg x) (by linarith), ?_⟩
  rw [← sub_nonpos, peak]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)

private lemma one_root {a : ℝ} (outside : a < 0 ∨ 4 / 27 < a) :
    {t | cubic t = a}.ncard = 1 := by
  obtain ⟨x, hx⟩ := root a
  apply Set.ncard_eq_one.mpr
  refine ⟨x, ?_⟩
  ext t
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · intro ht
    by_contra ne
    have range := between (ht.trans hx.symm) ne
    rcases outside with h | h <;> linarith
  · rintro rfl
    exact hx

private lemma boundaries {a : ℝ} (ha : a = 0 ∨ a = 4 / 27) :
    {t | cubic t = a}.ncard = 2 := by
  apply Set.ncard_eq_two.mpr
  rcases ha with rfl | rfl
  · refine ⟨0, -1, by norm_num, ?_⟩
    ext t
    simp only [Set.mem_ofPred_eq, cubic, mul_eq_zero, sq_eq_zero_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    exact or_congr_right ⟨fun h => by linarith, fun h => by linarith⟩
  · refine ⟨-(2 / 3), 1 / 3, by norm_num, ?_⟩
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [← sub_eq_zero, peak, mul_eq_zero, sq_eq_zero_iff, sub_eq_zero]
    exact or_congr_left ⟨fun h => by linarith, fun h => by linarith⟩

private lemma third {x y z : ℝ} (xy : cubic x = cubic y) (xz : cubic x = cubic z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : x + y + z + 1 = 0 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hyz)
  linarith [factor xy hxy, factor xz hxz]

private lemma three_roots {a : ℝ} (lo : 0 < a) (hi : a < 4 / 27) :
    {t | cubic t = a}.ncard = 3 := by
  have left : cubic (-1) < a := by simpa [cubic] using lo
  have top : a < cubic (-(2 / 3)) := by
    rw [show cubic (-(2 / 3)) = 4 / 27 by norm_num [cubic]]
    exact hi
  have bottom : cubic 0 < a := by simpa [cubic] using lo
  have right : a < cubic 1 := by unfold cubic; linarith
  obtain ⟨x, ⟨_, hx⟩, ex⟩ := intermediate_value_Ioo (show (-1 : ℝ) ≤ -(2 / 3) by norm_num)
    continuous_cubic.continuousOn (show a ∈ Set.Ioo _ _ from ⟨left, top⟩)
  obtain ⟨y, ⟨hy₁, hy₂⟩, ey⟩ := intermediate_value_Ioo' (show -(2 / 3 : ℝ) ≤ 0 by norm_num)
    continuous_cubic.continuousOn (show a ∈ Set.Ioo _ _ from ⟨bottom, top⟩)
  obtain ⟨z, ⟨hz, _⟩, ez⟩ := intermediate_value_Ioo (show (0 : ℝ) ≤ 1 by norm_num)
    continuous_cubic.continuousOn (show a ∈ Set.Ioo _ _ from ⟨bottom, right⟩)
  have hxy := (hx.trans hy₁).ne
  have hyz := (hy₂.trans hz).ne
  have hxz := ((hx.trans hy₁).trans (hy₂.trans hz)).ne
  apply Set.ncard_eq_three.mpr
  refine ⟨x, y, z, hxy, hxz, hyz, ?_⟩
  ext t
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro et
    by_cases tx : t = x
    · exact Or.inl tx
    by_cases ty : t = y
    · exact Or.inr (Or.inl ty)
    have a₁ := third (ex.trans ey.symm) (ex.trans ez.symm) hxy hxz hyz
    have a₂ := third (ex.trans ey.symm) (ex.trans et.symm) hxy (Ne.symm tx) (Ne.symm ty)
    exact Or.inr (Or.inr (by linarith))
  · rintro (rfl | rfl | rfl) <;> assumption

public theorem solution (a : ℝ) :
    {f | Solves a f}.ncard =
      if a = 0 ∨ a = 4 / 27 then 2 else if 0 < a ∧ a < 4 / 27 then 3 else 1 := by
  rw [reduce]
  split
  · exact boundaries ‹_›
  split
  · rename_i h
    exact three_roots h.1 h.2
  apply one_root
  by_cases h : a < 0
  · exact Or.inl h
  right
  by_contra! h'
  have lo : 0 < a := lt_of_le_of_ne (le_of_not_gt h) (fun e => ‹¬(_ ∨ _)› (.inl e.symm))
  have hi : a < 4 / 27 := lt_of_le_of_ne h' (fun e => ‹¬(_ ∨ _)› (.inr e))
  exact ‹¬(_ ∧ _)› ⟨lo, hi⟩

end Bariz.Turkey.TST2017.P7
