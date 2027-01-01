module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2010, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h364705p2004372)

## Restatement

Let $D$ vary inside triangle $ABC$, and let $E=BD\cap AC$ and
$F=CD\cap AB$. Whenever $A,E,D,F$ are concyclic, denote their circle
by $\Gamma_D$. Prove that all the circles $\Gamma_D$ pass through a
fixed point other than $A$.

## Solution

Take $A$ as origin and $\overrightarrow{AB},\overrightarrow{AC}$ as basis.
Put $b=AC$, $c=AB$ and $h=\overrightarrow{AB}\cdot\overrightarrow{AC}$.
For $D=(u,v)$, we have
$$
E=\left(0,\frac{v}{1-u}\right),\qquad
F=\left(\frac{u}{1-v},0\right).
$$
Write the equation of $\Gamma_D$ as
$$
c^2x^2+2hxy+b^2y^2=px+qy.
$$
Substituting $F,E$ gives $p(1-v)=c^2u$ and $q(1-u)=b^2v$.
Substituting $D$ now gives $(2h-p-q)uv=0$, so $p+q=2h$.

If such a circle exists, then $h>0$, since $p,q$ are positive. All these
circles pass through $(t,t)$ where $t=2h/(b^2+c^2+2h)$, a fixed point
on the median from $A$ distinct from $A$. $\square$
-/

namespace Bariz.Turkey.TST2010.P5

@[expose] public def On (b c h p q x y : ℝ) : Prop :=
  c ^ 2 * x ^ 2 + 2 * h * x * y + b ^ 2 * y ^ 2 = p * x + q * y

@[expose] public def Admissible (b c h p q : ℝ) : Prop :=
  ∃ u v : ℝ, 0 < u ∧ 0 < v ∧ u + v < 1 ∧ On b c h p q u v ∧
    On b c h p q 0 (v / (1 - u)) ∧ On b c h p q (u / (1 - v)) 0

private lemma coefficients {b c h p q : ℝ} (hb : 0 < b) (hc : 0 < c)
    (a : Admissible b c h p q) : p + q = 2 * h ∧ 0 < h := by
  obtain ⟨u, v, hu, hv, inside, d, e, f⟩ := a
  have su : 0 < 1 - u := by linarith
  have sv : 0 < 1 - v := by linarith
  unfold On at d e f
  simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), zero_add, add_zero] at e f
  field_simp at e f
  have sum : p + q = 2 * h := by
    apply mul_right_cancel₀ (mul_pos hu hv).ne'
    linear_combination u * f + v * e - d
  have hp : 0 < p := pos_of_mul_pos_right (f ▸ by positivity : 0 < (1 - v) * p) sv.le
  have hq : 0 < q := pos_of_mul_pos_right (by rw [← e, zero_mul, zero_add]; positivity) su.le
  exact ⟨sum, by linarith⟩

public theorem solution {b c h : ℝ} (hb : 0 < b) (hc : 0 < c) :
    ∃ t : ℝ, t ≠ 0 ∧ ∀ p q, Admissible b c h p q → On b c h p q t t := by
  by_cases hp : 0 < h
  · refine ⟨2 * h / (b ^ 2 + c ^ 2 + 2 * h), by positivity, fun p q a => ?_⟩
    obtain ⟨sum, _⟩ := coefficients hb hc a
    unfold On
    rw [← add_mul, sum]
    field_simp
    ring
  · exact ⟨1, one_ne_zero, fun _ _ a => (hp (coefficients hb hc a).2).elim⟩

end Bariz.Turkey.TST2010.P5
