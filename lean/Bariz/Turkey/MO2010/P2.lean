module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Mathematical Olympiad 2010, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h382468p2119596)

## Restatement

Let $P$ be an interior point of triangle $ABC$, off the median from $A$,
with $\angle CAP=\angle BCP$. Put $B'=BP\cap CA$ and $C'=CP\cap AB$.
Line $AP$ meets the circumcircle of $ABC$ again at $Q$. Line $B'Q$
meets $CC'$ at $R$ and the parallel to $AC$ through $P$ at $S$.
Suppose that $T=B'C'\cap QB$ lies on the opposite side of $AB$ from $C$.
Prove that
$$
\angle BAT=\angle BB'Q\quad\Longleftrightarrow\quad SQ=RB'.
$$

## Solution

Since $\angle CBQ=\angle CAQ=\angle BCP$, we have $CP\parallel BQ$.
Take $B=(0,0)$, $Q=(1,0)$ and $P=(x,h)$ with $h>0$. Write
$C'=P-zQ$, $C=P+wQ$, with $z,w>0$. As $Q,P,A$ are collinear
in this order and $C'$ lies between $B,A$, we get
$$
0<z<1,\quad A=\frac{P-zQ}{1-z},\quad
B'=sP,\qquad s=\frac{z+w}{z+w-zw}.
$$
Indeed, $P$ divides $C'C$ in the ratio $z:w$, so
$(z+w)P=(1-z)wA+zC+zwB$. This also shows that $w\ne1$, since
$P$ is off the median.

The line $B'C'$ meets the horizontal axis at
$T=-\frac{z+w}{w}Q$. Comparing heights on $B'Q$, and using
$PS\parallel AB'$, gives
$$
\frac{RB'}{QB'}=\frac{s-1}s,\qquad \frac{SQ}{QB'}=\frac{PQ}{AQ}=1-z.
$$
Thus $SQ=RB'$ if and only if $sz=1$.

Put $U=x^2+h^2$. Substituting $A,C$ in the circumcircle equation
$X^2+Y^2=X+kY$ gives
$$
\frac{(x-z)^2+h^2}{1-z}=U+2wx+w^2-w-z.
$$
The cotangents of the two angles satisfy
$$
\begin{aligned}
h\cot\angle BAT&=\frac{w}{z+w}\frac{(x-z)^2+h^2}{1-z}+x-z,\\
h\cot\angle BB'Q&=sU-x.
\end{aligned}
$$
Subtracting and using the circle equation to eliminate $U$ gives
$(1-w)(1-sz)$. Since $w\ne1$, the cotangents are equal exactly
when $sz=1$, completing the proof. $\square$

## Formalization

The coordinates are normalized as above. We use the dot product
divided by the absolute determinant for each cotangent, and ratios
along $QB'$ for both lengths.
-/

namespace Bariz.Turkey.MO2010.P2

private lemma identity {x h z w s : ℝ} (hz : 0 < z) (hw : 0 < w)
    (line : s * (z + w - z * w) = z + w)
    (arc : (x - z) ^ 2 + h ^ 2 =
      (1 - z) * (x ^ 2 + h ^ 2 + 2 * w * x + w ^ 2 - w - z)) :
    w / (z + w) * (x ^ 2 + h ^ 2 + 2 * w * x + w ^ 2 - w - z) +
      x - z - (s * (x ^ 2 + h ^ 2) - x) = (1 - w) * (1 - s * z) := by
  have ne := right_ne_zero_of_mul (line.trans_ne (add_pos hz hw).ne')
  apply mul_left_cancel₀ ne
  apply mul_left_cancel₀ (add_pos hz hw).ne'
  have frac := mul_div_cancel₀ w (add_pos hz hw).ne'
  linear_combination (z + w - z * w) *
    (x ^ 2 + h ^ 2 + 2 * w * x + w ^ 2 - w - z) * frac -(w ^ 2 + z + w) * arc +
    (z + w) * (z * (1 - w) - (x ^ 2 + h ^ 2)) * line

public theorem solution {x h z w k s : ℝ}
    (hh : 0 < h) (hz : 0 < z) (lt : z < 1) (hw : 0 < w) (off : w ≠ 1)
    (a : (x - z) ^ 2 + h ^ 2 = (1 - z) * (x - z + k * h))
    (c : (x + w) ^ 2 + h ^ 2 = x + w + k * h)
    (line : s * (z + w - z * w) = z + w) :
    (w / (z + w) * (((x - z) ^ 2 + h ^ 2) / (1 - z)) + x - z) / h =
      (s * (x ^ 2 + h ^ 2) - x) / h ↔ 1 - z = (s - 1) / s := by
  have arc : (x - z) ^ 2 + h ^ 2 =
      (1 - z) * (x ^ 2 + h ^ 2 + 2 * w * x + w ^ 2 - w - z) := by
    linear_combination a - (1 - z) * c
  have hs := left_ne_zero_of_mul (line.trans_ne (add_pos hz hw).ne')
  rw [arc, mul_div_cancel_left₀ _ (sub_ne_zero.mpr lt.ne'), div_left_inj₀ hh.ne',
    ← sub_eq_zero, identity hz hw line arc, mul_eq_zero,
    or_iff_right (sub_ne_zero.mpr (Ne.symm off)), eq_div_iff hs]
  constructor <;> intro h <;> linarith

end Bariz.Turkey.MO2010.P2
