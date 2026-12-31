module

public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2022, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2800669p24671014)

## Restatement

Find all functions $f:\mathbb Q_{>0}\to\mathbb Q$ satisfying
$$
f(x)+f(y)=\left(f(x+y)+\frac1{x+y}\right)(1-xy+f(xy))
$$
for all positive rationals $x,y$.

## Solution

**Answer.** $f(x)=x-1/x$.

Write $P(x,y)$ for the given equation and put $c=f(1)$.
By $P(1,1)$, either $c=0$ or $f(2)=3/2$.

Suppose $c\ne0$. Then $f(2)=3/2$, so $P(2,2)$ gives
$$
3=(f(4)+1/4)(f(4)-3).
$$
Hence $f(4)=15/4$ or $-1$. On the other hand, by $P(2,1)$ and $P(3,1)$,
$$
f(3)=8/3+2c,\qquad 8/3+3c=(f(4)+1/4)(2/3+2c).
$$
The first choice gives $c=0$, so $f(4)=-1$ and $c=-19/27$. Now
$P(4,1)$ and $P(5,1)$ give $f(5)=61/270$ and $f(6)=-245/6114$.
This contradicts $P(2,3)$, whose left side is positive while its
right side is negative.

Thus $c=0$ and $P(x,1/x)$ yields $f(1/x)=-f(x)$. Comparing
$P(1/2,1/2)$ and $P(2,2)$, we obtain
$$
f(4)-3/4=2f(2)=(f(4)+1/4)(f(4)-3).
$$
If $f(4)=0$, then $f(2)=-3/8$ and $P(2,1)$ gives $f(3)=-2/33$,
contradicting $P(3,1)$. Hence $f(4)=15/4$ and $f(2)=3/2$.

Call $x$ good if $f(x)=x-1/x$. We have shown that $1,2$ are good,
and the reciprocal of a good number is good. If $x$ is good and
$x\ne1$, then $P(x,1)$ gives
$$
x-\frac1x=\left(f(x+1)+\frac1{x+1}\right)\left(1-\frac1x\right),
$$
so $x+1$ is good too. Thus all positive rationals $a/b$ are good by
induction on $a+b$. Indeed, if $a>b$ apply the result to $(a-b)/b$
and add one. If $a<b$ apply it to $(b-a)/a$, add one and take the
reciprocal. Finally, direct substitution verifies the answer. $\square$
-/

namespace Bariz.Turkey.TST2022.P2

/-- Only the restriction to positive rationals is relevant. -/
@[expose] public def Equation (f : ℚ → ℚ) : Prop :=
  ∀ x y : ℚ, 0 < x → 0 < y → f x + f y =
    (f (x + y) + 1 / (x + y)) * (1 - x * y + f (x * y))

variable {f : ℚ → ℚ} (h : Equation f)
include h

private lemma at_one : f 1 = 0 := by
  by_contra ne
  have h11 := h 1 1 (by decide) (by decide)
  have h22 := h 2 2 (by decide) (by decide)
  have h21 := h 2 1 (by decide) (by decide)
  have h31 := h 3 1 (by decide) (by decide)
  norm_num at h11 h22 h21 h31
  have two : f 2 = 3 / 2 := by
    have : (f 2 - 3 / 2) * f 1 = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right ne)
  rw [two] at h22 h21
  have four : f 4 = -1 := by
    have : (f 4 + 1) * (f 4 - 15 / 4) = 0 := by linarith
    rcases mul_eq_zero.mp this with a | b
    · linarith
    · rw [sub_eq_zero.mp b] at h31
      exact (ne (by linarith)).elim
  rw [four] at h31
  have c : f 1 = -19 / 27 := by linarith
  have three : f 3 = 34 / 27 := by linarith
  have h41 := h 4 1 (by decide) (by decide)
  have h51 := h 5 1 (by decide) (by decide)
  have h23 := h 2 3 (by decide) (by decide)
  norm_num at h41 h51 h23
  rw [four, c] at h41
  have five : f 5 = 61 / 270 := by linarith
  rw [five, c] at h51
  have six : f 6 = -245 / 6114 := by linarith
  rw [two, three, five, six] at h23
  norm_num at h23

private lemma inverse {x : ℚ} (hx : 0 < x) : f (1 / x) = -f x := by
  have a := h x (1 / x) hx (by positivity)
  rw [mul_one_div_cancel hx.ne', at_one h] at a
  linarith

private lemma at_two : f 2 = 3 / 2 := by
  have half := h (1 / 2) (1 / 2) (by norm_num) (by norm_num)
  have h22 := h 2 2 (by decide) (by decide)
  norm_num at half h22
  rw [inverse h (by decide : (0 : ℚ) < 2), inverse h (by decide : (0 : ℚ) < 4),
    at_one h] at half
  have prod : f 4 * (f 4 - 15 / 4) = 0 := by linarith
  rcases mul_eq_zero.mp prod with bad | good
  · have two : f 2 = -3 / 8 := by linarith
    have h21 := h 2 1 (by decide) (by decide)
    have h31 := h 3 1 (by decide) (by decide)
    norm_num at h21 h31
    rw [at_one h, two] at h21
    rw [at_one h, bad] at h31
    linarith
  · linarith

private def Good (f : ℚ → ℚ) (x : ℚ) := f x = x - 1 / x

private lemma reciprocal {x : ℚ} (hx : 0 < x) (g : Good f x) : Good f (1 / x) := by
  unfold Good at *
  rw [inverse h hx, g, one_div_one_div]
  ring

private lemma shift {x : ℚ} (hx : 0 < x) (g : Good f x) : Good f (x + 1) := by
  unfold Good at *
  by_cases e : x = 1
  · rw [e, show (1 : ℚ) + 1 = 2 by norm_num, at_two h]
    norm_num
  have nz : 1 - 1 / x ≠ 0 := by
    intro he
    have eq := (div_eq_iff hx.ne').mp (sub_eq_zero.mp he).symm
    exact e (by linarith)
  have a := h x 1 hx (by decide)
  rw [mul_one, g, at_one h] at a
  have id : x - 1 / x = (x + 1) * (1 - 1 / x) := by
    field_simp
    ring
  apply mul_right_cancel₀ nz
  linarith

private lemma fractions (n : ℕ) :
    ∀ a b : ℕ, 0 < a → 0 < b → a + b ≤ n → Good f (a / (b : ℚ)) := by
  induction n with
  | zero => intros; omega
  | succ n ih =>
    have larger (a b : ℕ) (hb : 0 < b) (lt : b < a) (le : a + b ≤ n + 1) :
        Good f (a / (b : ℚ)) := by
      have d := Nat.sub_pos_of_lt lt
      have e : (a : ℚ) / b = ((a - b : ℕ) : ℚ) / b + 1 := by
        rw [Nat.cast_sub lt.le]
        field_simp
        ring
      rw [e]
      exact shift h (by positivity) (ih _ _ d hb (by omega))
    intro a b ha hb le
    rcases lt_trichotomy a b with lt | rfl | lt
    · have g := reciprocal h (show 0 < (b : ℚ) / a by positivity) (larger b a ha lt (by omega))
      rwa [one_div, inv_div] at g
    · rw [div_self (by positivity)]
      unfold Good
      rw [at_one h]
      norm_num
    · exact larger a b hb lt le

omit h in
public theorem solution (f : ℚ → ℚ) :
    Equation f ↔ ∀ x : ℚ, 0 < x → f x = x - 1 / x := by
  constructor
  · intro eq x hx
    have hnum := Rat.num_pos.mpr hx
    have g := fractions eq (x.num.toNat + x.den) x.num.toNat x.den
      (by omega) x.den_pos le_rfl
    have cast : (x.num.toNat : ℚ) = (x.num : ℚ) := by
      exact_mod_cast Int.toNat_of_nonneg hnum.le
    rw [cast, Rat.num_div_den] at g
    exact g
  · intro g x y hx hy
    rw [g x hx, g y hy, g _ (add_pos hx hy), g _ (mul_pos hx hy)]
    field_simp
    ring

end Bariz.Turkey.TST2022.P2
