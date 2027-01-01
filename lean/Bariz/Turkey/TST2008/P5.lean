module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Turkey Team Selection Test 2008, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h197667p1087182)

## Restatement

Let $D$ be a point on side $BC$ of triangle $ABC$ such that
$$
AD=\frac{BD^2}{AB+AD}=\frac{CD^2}{AC+AD}.
$$
A point $E$ lies on ray $AD$ beyond $D$ and satisfies
$$
CD=\frac{DE^2}{CD+CE}.
$$
Prove that $AE=AB+AC$.

## Solution

We use $AD$ as the unit of length. Put $u=BD$, $v=CD$, $w=DE/CD$
and $t=\cos\angle ADB$. Then
$$
AB=u^2-1,\qquad AC=v^2-1,\qquad CE=v(w^2-1).
$$
In particular $u,v,w>1$. Applying the cosine law to triangles $ADB$,
$ADC$ and $CDE$ gives
$$
u^3-3u=-2t,\qquad v^3-3v=2t,\qquad w^3-3w=-2t.
$$
Subtracting the first and third equations gives
$(u-w)(u^2+uw+w^2-3)=0$, hence $u=w$. Adding the first two and
dividing by $u+v$ gives $u^2-uv+v^2=3$. Thus
$$
AB+AC=u^2+v^2-2=1+uv=AD+DE=AE.
$$
$\square$

## Formalization

Lengths are in units of $AD$. The cosine law records the three triangles,
using the supplementary angles at $D$.
-/

namespace Bariz.Turkey.TST2008.P5

private lemma cubic {u a t : ℝ} (hu : 0 < u) (ha : 0 < a)
    (eq : 1 = u ^ 2 / (a + 1)) (cosine : a ^ 2 = 1 + u ^ 2 - 2 * u * t) :
    a = u ^ 2 - 1 ∧ 1 < u ∧ u ^ 3 - 3 * u = -2 * t := by
  rw [eq_div_iff (by positivity)] at eq
  have ha' : a = u ^ 2 - 1 := by linarith
  refine ⟨ha', by nlinarith, ?_⟩
  rw [ha'] at cosine
  apply mul_left_cancel₀ hu.ne'
  linear_combination cosine

public theorem solution {u v d a b c t : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hd : 0 < d)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ab : a ^ 2 = 1 + u ^ 2 - 2 * u * t)
    (ac : b ^ 2 = 1 + v ^ 2 + 2 * v * t)
    (ce : c ^ 2 = v ^ 2 + d ^ 2 - 2 * v * d * t)
    (first : 1 = u ^ 2 / (a + 1)) (second : 1 = v ^ 2 / (b + 1))
    (third : v = d ^ 2 / (v + c)) : 1 + d = a + b := by
  obtain ⟨a', up, u'⟩ := cubic hu ha first ab
  obtain ⟨b', _, v'⟩ := cubic hv hb second (t := -t) (by linarith only [ac])
  have eq : 1 = (d / v) ^ 2 / (c / v + 1) := by
    rw [eq_div_iff (by positivity)] at third ⊢
    field_simp
    linarith only [third]
  have scaled : (c / v) ^ 2 = 1 + (d / v) ^ 2 - 2 * (d / v) * t := by
    field_simp
    linarith only [ce]
  obtain ⟨_, wp, w'⟩ := cubic (div_pos hd hv) (div_pos hc hv) eq scaled
  have same : d / v = u := by
    have pos : 0 < u ^ 2 + u * (d / v) + (d / v) ^ 2 - 3 := by nlinarith
    apply mul_right_cancel₀ pos.ne'
    linear_combination w' - u'
  have uv : u ^ 2 - u * v + v ^ 2 = 3 := by
    apply mul_left_cancel₀ (add_pos hu hv).ne'
    linear_combination u' + v'
  rw [div_eq_iff hv.ne'] at same
  linarith only [a', b', same, uv]

end Bariz.Turkey.TST2008.P5
