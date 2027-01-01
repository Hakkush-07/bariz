module

public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 1993, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h416878p2348821)

## Restatement

Determine all functions $f:\mathbb Q_{>0}\to\mathbb Q_{>0}$ satisfying
$$
f\left(x+\frac yx\right)=f(x)+f\left(\frac yx\right)+2y
$$
for all positive rational numbers $x,y$.

## Solution

Replace $y$ by $xy$ and put $g(x)=f(x)-x^2$. The equation becomes
$g(x+y)=g(x)+g(y)$. By induction $g(nx)=ng(x)$ for every positive
integer $n$. For $x=m/n$ we obtain $ng(x)=g(m)=mg(1)$, giving
$f(x)=x^2+cx$ with $c=g(1)$. If $c<0$, then $f(-c)=0$, which is
impossible. Conversely, every nonnegative rational $c$ gives positive
values and satisfies the equation by expansion. $\square$
-/

namespace Bariz.Turkey.TST1993.P6

public theorem solution (f : ℚ → ℚ) :
    ((∀ x > 0, 0 < f x) ∧
      ∀ x y : ℚ, 0 < x → 0 < y → f (x + y / x) = f x + f (y / x) + 2 * y) ↔
    ∃ c : ℚ, 0 ≤ c ∧ ∀ x > 0, f x = x ^ 2 + c * x := by
  constructor
  · rintro ⟨pos, h⟩
    let g (x) := f x - x ^ 2
    have add (x y : ℚ) (hx : 0 < x) (hy : 0 < y) : g (x + y) = g x + g y := by
      have e := h x (x * y) hx (mul_pos hx hy)
      rw [mul_div_cancel_left₀ _ hx.ne'] at e
      unfold g
      linarith
    have times (x : ℚ) (hx : 0 < x) (n : ℕ) (hn : 0 < n) : g (n * x) = n * g x := by
      induction n, hn using Nat.le_induction with
      | base => simp
      | succ n hn ih =>
        rw [Nat.cast_succ, add_mul, one_mul, add _ _ (by positivity) hx, ih]
        ring
    have formula (x : ℚ) (hx : 0 < x) : f x = x ^ 2 + g 1 * x := by
      have hp := Rat.num_pos.mpr hx
      have hd := x.den_pos
      have e : (x.num.toNat : ℚ) = (x.num : ℚ) := by
        exact_mod_cast Int.toNat_of_nonneg hp.le
      have he : (x.den : ℚ) * x = x.num.toNat * (1 : ℚ) := by
        rw [mul_one, e, mul_comm]
        exact (div_eq_iff (by positivity : (x.den : ℚ) ≠ 0)).mp (Rat.num_div_den x) |>.symm
      have t := congrArg g he
      rw [times _ hx _ hd, times _ one_pos _ (by omega)] at t
      apply sub_eq_iff_eq_add'.mp
      change g x = g 1 * x
      apply mul_left_cancel₀ (by positivity : (x.den : ℚ) ≠ 0)
      linarith only [t, congrArg (fun z => z * g 1) he]
    refine ⟨g 1, ?_, formula⟩
    by_contra! hc
    have hp := neg_pos.mpr hc
    linarith [formula _ hp, pos _ hp]
  · rintro ⟨c, hc, h⟩
    constructor
    · intro x hx
      rw [h _ hx]
      positivity
    · intro x y hx hy
      have e := div_pos hy hx
      rw [h _ (add_pos hx e), h _ hx, h _ e]
      field_simp
      ring

end Bariz.Turkey.TST1993.P6
