module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Mathematical Olympiad 1994, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h112313p638056)

## Restatement

Let $ABCD$ be cyclic with $\angle BAD<90^\circ$ and
$\angle BCA=\angle DCA$. Choose $E$ on $DA$ so that $BD=2DE$.
The parallel to $CD$ through $E$ meets $AC$ at $F$. Prove that
$$
\frac{AC\cdot BD}{AB\cdot FC}=2.
$$

## Solution

The equal angles at $C$ subtend equal chords, so $AB=AD$.
The parallel gives $AF/AC=AE/AD$. Subtracting from $1$,
$$
\frac{FC}{AC}=\frac{DE}{AD}=\frac{BD}{2AB},
$$
which gives the claim. $\square$

## Formalization

Set $C=(0,0)$, $A=(a,0)$, $B=t(u,v)$, $D=w(u,-v)$ with
$u^2+v^2=1$. The circle has equation $x^2+y^2=ax+ky$.
Write $b=AB$, $d=AD$, $h=BD$, $e=DE/DA$ and $f=FC$.
The parallel condition is the vanishing determinant of
$E-F=(1-e)D+eA-F$ and $D$.
-/

namespace Bariz.Turkey.MO1994.P2

public theorem solution {a t w u v k b d h e f : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hh : 0 < h)
    (ht : 0 < t) (hw : 0 < w) (hv : 0 < v) (unit : u ^ 2 + v ^ 2 = 1)
    (onB : t ^ 2 = a * (t * u) + k * (t * v))
    (onD : w ^ 2 = a * (w * u) - k * (w * v))
    (ab : b ^ 2 = (a - t * u) ^ 2 + (t * v) ^ 2)
    (ad : d ^ 2 = (a - w * u) ^ 2 + (w * v) ^ 2)
    (cut : h = 2 * (e * d))
    (par : ((1 - e) * (w * u) + e * a - f) * (w * v) = (1 - e) * (w * v) * (w * u)) :
    a * h / (b * f) = 2 := by
  have bt : t = a * u + k * v := by
    apply mul_left_cancel₀ ht.ne'
    linear_combination onB
  have dw : w = a * u - k * v := by
    apply mul_left_cancel₀ hw.ne'
    linear_combination onD
  have eq : b = d := by
    apply mul_right_cancel₀ (add_pos hb hd).ne'
    linear_combination ab - ad + (t ^ 2 - w ^ 2) * unit + (t - w) * (bt + dw)
  have fc : e * a = f := by
    apply mul_right_cancel₀ (mul_pos hw hv).ne'
    linear_combination par
  rw [eq]
  have prod : a * h = 2 * (d * f) := by rw [cut, ← fc]; ring
  have pos : 0 < d * f := by linarith only [prod, mul_pos ha hh]
  exact (div_eq_iff pos.ne').mpr prod

end Bariz.Turkey.MO1994.P2
