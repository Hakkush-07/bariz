module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Turkey JBMO Team Selection Test 2014, Problem 7

[Problem on AoPS](https://artofproblemsolving.com/community/c6h594600p3526782)

## Restatement

A line meets $AB$ beyond $B$ at $F$, the sides $AC,BC$ of triangle
$ABC$ at $D,E$, respectively, and the internal bisector of $\angle BAC$
at $P$. Suppose $CD=CE$ and $P$ lies inside the triangle. Prove that
$$
FB\cdot FA+CP^2=CF^2\quad\Longleftrightarrow\quad AD\cdot BE=PD^2.
$$

## Solution

Take $D=(-1,0)$, $E=(1,0)$, $C=(0,h)$ and put $F=(f,0)$, $P=(p,0)$.
Then $f>1$ and $-1<p<1$. Set $a=AD/CD$ and $b=BE/CE$. Thus
$A=(-1-a,-ah)$ and $B=(1+b,-bh)$. Comparing the horizontal and vertical
components of $\overrightarrow{FB}$ and $\overrightarrow{FA}$ gives
$$
\frac{FB}{FA}=\frac ba=\frac{f-1-b}{f+1+a}.
$$
Write $T=FB\cdot FA$ and $U=AD\cdot BE=ab(1+h^2)$. Now
$$
T=\frac ba\big((f+1+a)^2+a^2h^2\big)
=U+\frac ba(f+1)(f+1+2a)=U+f^2-1.
$$
By the angle bisector theorem in $ADF$,
$(1+p)/(f-p)=AD/FA$. Squaring and using $FB/FA=b/a$ gives
$T(1+p)^2=U(f-p)^2$. Substituting for $T$ and cancelling $f+1$, we get
$$
U(f-1-2p)=(1+p)^2(f-1).
$$

The left side of the proposed equivalence says $U=1-p^2$, while the
right side says $U=(1+p)^2$. Substituting the first value into the
last identity gives $2p(1+p)(f-p)=0$, and substituting the second
gives $2p(1+p)^2=0$. Either forces $p=0$, when the two values agree.
$\square$
-/

namespace Bariz.Turkey.JTST2014.P7

private lemma criterion {T U f p : ℝ} (hf : 1 < f) (hl : -1 < p) (hr : p < 1)
    (diff : T = U + f ^ 2 - 1) (bis : T * (1 + p) ^ 2 = U * (f - p) ^ 2) :
    T + p ^ 2 = f ^ 2 ↔ U = (1 + p) ^ 2 := by
  have rel : U * (f - 1 - 2 * p) = (1 + p) ^ 2 * (f - 1) := by
    apply mul_left_cancel₀ (show f + 1 ≠ 0 by linarith)
    linear_combination (1 + p) ^ 2 * diff - bis
  have h : 0 < 1 + p := by linarith
  constructor
  · intro left
    have hp : p = 0 := by
      apply mul_left_cancel₀ (mul_pos h (show 0 < f - p by linarith)).ne'
      linear_combination ((f - 1 - 2 * p) * (left - diff) - rel) / 2
    rw [hp] at left ⊢
    linarith
  · intro right
    have hp : p = 0 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 h.ne')
      linear_combination ((f - 1 - 2 * p) * right - rel) / 2
    rw [hp] at right ⊢
    linarith

/-- The lengths of FA, FB and AD are x, y and d, respectively. -/
public theorem solution {a b h f p x y d : ℝ} (ha : 0 < a)
    (hf : 1 < f) (hl : -1 < p) (hr : p < 1)
    (v : a * y = b * x) (w : b * (f + 1 + a) = a * (f - 1 - b))
    (fa : x ^ 2 = (f + 1 + a) ^ 2 + (a * h) ^ 2) (ad : d ^ 2 = a ^ 2 * (1 + h ^ 2))
    (bisector : (1 + p) * x = (f - p) * d) :
    y * x + (p ^ 2 + h ^ 2) = f ^ 2 + h ^ 2 ↔ a * b * (1 + h ^ 2) = (1 + p) ^ 2 := by
  have diff : y * x = a * b * (1 + h ^ 2) + f ^ 2 - 1 := by
    apply mul_left_cancel₀ ha.ne'
    linear_combination x * v + b * fa + (f + 1) * w
  have angle : y * x * (1 + p) ^ 2 = a * b * (1 + h ^ 2) * (f - p) ^ 2 := by
    apply mul_left_cancel₀ ha.ne'
    linear_combination x * (1 + p) ^ 2 * v +
      b * ((1 + p) * x + (f - p) * d) * bisector + b * (f - p) ^ 2 * ad
  rw [← add_assoc, add_left_inj]
  exact criterion hf hl hr diff angle

end Bariz.Turkey.JTST2014.P7
