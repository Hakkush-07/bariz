module

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey JBMO Team Selection Test 2022, Problem 7

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2802503p24693226)

## Restatement

In a triangle $ABC$ with $\angle ABC<\angle BCA$, let $K$ be the
excenter opposite $B$. The line $AK$ meets $BC$ at $D$. Let $E$ be
the circumcenter of $BKC$. Prove that
$$
\frac1{KA}=\frac1{KD}+\frac1{KE}.
$$

## Solution

The archived statement says the excenter opposite $A$. In that case
$D$ lies between $A$ and $K$, giving $KD<KA$, which is impossible
in this identity. The angle chase in the discussion uses the internal
bisector at $B$ and the external bisector at $A$.

Take $BC=1$, $AC=b$, $AB=c$, and put $u=c-b$, so $0<u<1$.
The barycentric coordinates of $K,D$ are respectively $(1:-b:c)$
and $(0:-b:c)$. Hence $(1+u)K=A+uD$ in vector notation, giving
$KA=u\cdot KD$.

Take $B=(0,0)$, $C=(1,0)$, $K=(x,y)$ and $E=(1/2,e)$. Then
$A=((1+u)x-c,(1+u)y)$. Using $AB=c$ and $AC=c-u$ gives
$$
(1+u)(x^2+y^2)=2cx,\qquad 2x=1+2c-u.
$$
Now $EK=EB$ gives $2ey=x^2+y^2-x$. Thus
$$
2(1+u)ey=x(2c-1-u),\qquad
2(1+u)y^2=x(1-u)(2c-1-u).
$$
We get $y=(1-u)e$. Finally,
$$
KA^2=(ux-c)^2+u^2y^2=(x-c)^2+y^2
=(1-u)^2(1/4+e^2)=(1-u)^2KE^2.
$$
Therefore $KA/KD+KA/KE=u+(1-u)=1$. $\square$
-/

namespace Bariz.Turkey.JTST2022.P7

/-- Normalize BC=1, AB=c and AC=c−u. In the frame B=(0,0), C=(1,0),
write K=(x,y), E=(1/2,e) and D=(d,0). The excenter (1:−b:c)
determines A=((1+u)x−c,(1+u)y). The lengths are KA=l, KD=m, KE=r. -/
public structure Figure (c u x y d e l m r : ℝ) : Prop where
  range : 0 < u ∧ u < 1
  height : 0 < y
  ab : ((1 + u) * x - c) ^ 2 + ((1 + u) * y) ^ 2 = c ^ 2
  ac : ((1 + u) * x - c - 1) ^ 2 + ((1 + u) * y) ^ 2 = (c - u) ^ 2
  onAK : ((1 + u) * x - c - d) * y = (1 + u) * y * (x - d)
  lengths : 0 < l ∧ 0 < m ∧ 0 < r
  ka : l ^ 2 = (u * x - c) ^ 2 + (u * y) ^ 2
  kd : m ^ 2 = (x - d) ^ 2 + y ^ 2
  ke : r ^ 2 = (x - 1 / 2) ^ 2 + (y - e) ^ 2
  eb : r ^ 2 = 1 / 4 + e ^ 2

public theorem solution {c u x y d e l m r : ℝ} (f : Figure c u x y d e l m r) :
    1 / l = 1 / m + 1 / r := by
  obtain ⟨hu, top⟩ := f.range
  obtain ⟨hl, hm, hr⟩ := f.lengths
  have side : 1 + u ≠ 0 := by positivity
  have dc : u * d = c := by
    apply mul_right_cancel₀ f.height.ne'
    linear_combination f.onAK
  have first : l = u * m := by
    apply (sq_eq_sq₀ hl.le (mul_pos hu hm).le).mp
    rw [f.ka, mul_pow u m, f.kd, ← dc]
    ring
  have norm : (1 + u) * (x ^ 2 + y ^ 2) = 2 * c * x := by
    apply mul_left_cancel₀ side
    linear_combination f.ab
  have coord : 2 * x = 1 + 2 * c - u := by
    apply mul_left_cancel₀ side
    linear_combination f.ab - f.ac
  have twice : 2 * e * y = x ^ 2 + y ^ 2 - x := by
    linear_combination f.ke - f.eb
  have proj : y = (1 - u) * e := by
    apply mul_left_cancel₀ (show 2 * (1 + u) * y ≠ 0 from
      mul_ne_zero (mul_ne_zero two_ne_zero side) f.height.ne')
    linear_combination (1 + u) * norm - (1 + u) * x * coord - (1 - u) * (1 + u) * twice
  have second : l = (1 - u) * r := by
    apply (sq_eq_sq₀ hl.le (mul_pos (sub_pos.mpr top) hr).le).mp
    calc
      l ^ 2 = (x - c) ^ 2 + y ^ 2 := by linear_combination f.ka + (u - 1) * norm
      _ = ((1 - u) * r) ^ 2 := by
        rw [show x - c = (1 - u) / 2 by linarith, proj, mul_pow _ r, f.eb]
        ring
  field_simp
  linear_combination -r * first - m * second

end Bariz.Turkey.JTST2022.P7
