module

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey EGMO Team Selection Test 2020, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2192721p16438357)

## Restatement

Let $A,B,C,D,E$ lie in this order on a circle $\Gamma$. Put
$M=AE\cap CD$ and $N=AB\cap CD$. The parallels through $M,N$ to
$EC,BC$, respectively, meet at $K$. Similarly, the parallels through
$M,N$ to $ED,BD$, respectively, meet at $L$. Prove that $DL$ and
$CK$ intersect on $\Gamma$.

## Solution

Take $C=(0,0)$, $D=(1,0)$ and write the equation of $\Gamma$ as
$x^2+y^2=x+gy$. Put
$$
u=x+gy,\qquad v=1-x+gy,\qquad H=1+g^2.
$$
Then $\Gamma$ has equation $uv=Hy^2$. Every point on it other than
$C,D$ is determined by its parameter $t=u/y$, since $v/y=H/t$.

Write $a,b,e$ for the parameters of $A,B,E$ and let $M=(m,0)$ and
$N=(n,0)$. The chord $AE$ has equation
$$
Hu+aev=H(a+e)y,
$$
as is seen by substituting $t=a,e$. Thus
$$
(m-1)ae=mH,\qquad (n-1)ab=nH.
$$
In particular $n(m-1)e=m(n-1)b$.

Write $u=ky$ for $CK$ and $v=ly$ for $DL$. To find $k$, let the
ordinate of $K$ be $p$. By the parallels,
$$
kp=m+ep=n+bp,
$$
so $(n-m)k=ne-mb$. Using the relation above gives
$$
(m-1)k=mb,\qquad(n-1)k=ne.
$$
Likewise, writing $q$ for the ordinate of $L$ gives
$$
lq=1-m+\frac He q=1-n+\frac Hb q.
$$
Hence
$$
(n-m)l=H\left(\frac{n-1}{e}-\frac{m-1}{b}\right).
$$
Multiplying by $k$ yields $kl=H$. Thus $CK$ and $DL$ meet at the point
of $\Gamma$ with parameter $k$. $\square$
-/

namespace Bariz.Turkey.GTST2020.P5

/-- In u=x+gy and v=1−x+gy, write CK as u=ky and DL as v=ly.
The ordinates of K,L are p,q. The four parallel conditions use
u/y for chords through C and v/y for chords through D. -/
public structure Figure (g a b e m n k l p q : ℝ) : Prop where
  params : a ≠ 0 ∧ b ≠ 0 ∧ e ≠ 0
  different : n ≠ m
  onAE : (m - 1) * a * e = m * (1 + g ^ 2)
  onAB : (n - 1) * a * b = n * (1 + g ^ 2)
  throughM : k * p = m + e * p
  throughN : k * p = n + b * p
  fromM : e * (l * q - (1 - m)) = (1 + g ^ 2) * q
  fromN : b * (l * q - (1 - n)) = (1 + g ^ 2) * q

variable {g a b e m n k l p q : ℝ}

private lemma product (f : Figure g a b e m n k l p q) : k * l = 1 + g ^ 2 := by
  obtain ⟨ha, hb, he⟩ := f.params
  have diff := sub_ne_zero.mpr f.different
  have rel : n * (m - 1) * e = m * (n - 1) * b := by
    apply mul_left_cancel₀ ha
    linear_combination n * f.onAE - m * f.onAB
  have first : (n - m) * k = n * e - m * b := by
    linear_combination (k - b) * f.throughM - (k - e) * f.throughN
  have left : (m - 1) * k = m * b := by
    apply mul_left_cancel₀ diff
    linear_combination (m - 1) * first + rel
  have right : (n - 1) * k = n * e := by
    linear_combination first + left
  have second : (n - m) * b * e * l =
      (1 + g ^ 2) * ((n - 1) * b - (m - 1) * e) := by
    linear_combination (b * l - (1 + g ^ 2)) * (-f.fromM) +
      (e * l - (1 + g ^ 2)) * f.fromN
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero diff hb) he)
  linear_combination k * second + (1 + g ^ 2) * (b * right - e * left)

public theorem solution (f : Figure g a b e m n k l p q) :
    ∃ x y : ℝ, x + g * y = k * y ∧ 1 - x + g * y = l * y ∧
      x ^ 2 + y ^ 2 = x + g * y := by
  have h := product f
  have nz : k + l - 2 * g ≠ 0 := by
    intro zero
    nlinarith [congrArg (k * ·) zero, sq_nonneg (k - g)]
  let y := 1 / (k + l - 2 * g)
  have ey : y * (k + l - 2 * g) = 1 := div_mul_cancel₀ _ nz
  refine ⟨(k - g) * y, y, by ring, by linear_combination -ey, ?_⟩
  linear_combination k * y * ey - y ^ 2 * h

end Bariz.Turkey.GTST2020.P5
