module

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2023, Problem 9

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3042081p27391807)

## Restatement

Points $A,B,K,L,X$ lie in that order on a circle $\Gamma$ with equal arcs
$\widehat{BK}$ and $\widehat{KL}$. The circle through $A$ tangent to $BK$ at $B$ meets segment
$KX$ at $P,Q$. The circle through $A$ tangent to $BL$ at $B$ meets segment
$BX$ again at $T$. Prove that $\angle PTB=\angle XTQ$.

## Solution

Take $B=(0,0)$ and $X=(1,0)$. Write $K=(vh,h)$, $L=(ul,l)$,
$T=(t,0)$, where $0<t<1$. The equations of $\Gamma$ and the two
circles through $A,B$ are respectively
$$
x^2+y^2=x+cy,\qquad x^2+y^2=s(x-vy),\qquad x^2+y^2=t(x-uy).
$$
Here the last two equations follow from tangency at $B$.

The radical axes through $A,B$ coincide. Comparing their coefficients,
$$
(s-1)(tu+c)=(t-1)(sv+c).
$$
Put $k=vh$. Substituting $K$ in $\Gamma$ gives $h(1+v^2)=v+c$.
Also $K$ lies on the perpendicular bisector of $BL$, which contains
the center $(1/2,c/2)$ of $\Gamma$. Thus $(2k-1)u+2h-c=0$. It follows
that $(1-2k)(u-v)=c+v$ and $(2-2k)(u-v)=c+u$. Substituting in the
preceding identity and canceling $u-v$ gives
$$
s(t+1-2k)=2t(1-k).
$$

Parametrize $KX$ by $Y(r)=(1+(k-1)r,hr)$. If $P=Y(p)$ and $Q=Y(q)$
then $p,q$ are the roots of
$$
((k-1)^2+h^2)r^2+(2k-2+s)r+1-s=0.
$$
Hence $(1-t)(p+q)+2(k-1)pq=0$ by Vieta's formulas and the last identity.
Equivalently,
$$
\frac{1+(k-1)p-t}{p}=-\frac{1+(k-1)q-t}{q}.
$$
The vectors $\overrightarrow{TP}/p$ and $\overrightarrow{TQ}/q$ are
therefore reflections in the vertical through $T$. This proves the desired
angle equality. $\square$
-/

namespace Bariz.Turkey.TST2023.P9

open InnerProductGeometry

@[expose] public noncomputable def Y (k h p : ℝ) : ℂ := ⟨1 + (k - 1) * p, h * p⟩

@[expose] public def gamma (c x y : ℝ) := x ^ 2 + y ^ 2 = x + c * y
@[expose] public def tangent (s v x y : ℝ) := x ^ 2 + y ^ 2 = s * (x - v * y)

/-- Write K=(k,h), L=(ul,l) and A=(a,b). The two tangent circles
have linear parts s(x−vy) and t(x−uy). -/
public structure Figure (k h u l v a b s t p q c : ℝ) : Prop where
  slopes : k = v * h ∧ v ≠ u
  heights : h ≠ 0 ∧ l ≠ 0 ∧ b ≠ 0
  arc : (k - u * l) ^ 2 + (h - l) ^ 2 = k ^ 2 + h ^ 2
  onK : gamma c k h
  onL : gamma c (u * l) l
  onA : gamma c a b ∧ tangent s v a b ∧ tangent t u a b
  onP : tangent s v (Y k h p).re (Y k h p).im
  onQ : tangent s v (Y k h q).re (Y k h q).im
  segment : 0 < p ∧ 0 < q ∧ p ≠ q ∧ 0 < t ∧ t < 1

variable {k h u l v a b s t p q c : ℝ} (f : Figure k h u l v a b s t p q c)
include f

private lemma axes : s * (t + 1 - 2 * k) = 2 * t * (1 - k) := by
  obtain ⟨e, r, w⟩ := f.onA
  unfold gamma at e
  unfold tangent at r w
  have ax : (s - 1) * (t * u + c) = (t - 1) * (s * v + c) := by
    apply mul_left_cancel₀ f.heights.2.2
    linear_combination (s - 1) * (w - e) - (t - 1) * (r - e)
  have bis : (2 * k - 1) * u + 2 * h - c = 0 := by
    apply mul_left_cancel₀ f.heights.2.1
    have eq := f.onL
    unfold gamma at eq
    linear_combination eq - f.arc
  have g : k * v + h = v + c := by
    apply mul_left_cancel₀ f.heights.1
    have eq := f.onK
    unfold gamma at eq
    linear_combination eq + (1 - k) * f.slopes.1
  apply mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm f.slopes.2))
  linear_combination ax + (s - t) * (2 * g - bis)

private lemma quadratic {r : ℝ} (on : tangent s v (Y k h r).re (Y k h r).im) :
    ((k - 1) ^ 2 + h ^ 2) * r ^ 2 + (2 * k - 2 + s) * r + 1 - s = 0 := by
  dsimp [tangent, Y] at on
  linear_combination on + s * r * f.slopes.1

private lemma symmetry :
    q * (1 + (k - 1) * p - t) = -(p * (1 + (k - 1) * q - t)) := by
  let d := (k - 1) ^ 2 + h ^ 2
  have pos : d ≠ 0 := by
    have := f.heights.1
    unfold d
    positivity
  have sp : d * (p + q) + (2 * k - 2 + s) = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr f.segment.2.2.1)
    unfold d
    linear_combination quadratic f f.onP - quadratic f f.onQ
  have pr : d * p * q = 1 - s := by
    unfold d at *
    linear_combination p * sp - quadratic f f.onP
  apply mul_left_cancel₀ pos
  linear_combination (1 - t) * sp + 2 * (k - 1) * pr + axes f

public theorem solution :
    EuclideanGeometry.angle (Y k h p) (t : ℂ) 0 =
      EuclideanGeometry.angle 1 (t : ℂ) (Y k h q) := by
  obtain ⟨hp, hq, _, ht, tx⟩ := f.segment
  let z := q * (1 + (k - 1) * p - t)
  let y := q * h * p
  have vec : q • (Y k h p - (t : ℂ)) = (⟨z, y⟩ : ℂ) := by
    apply Complex.ext <;> simp [Y, z, y]; ring
  have vec' : p • (Y k h q - (t : ℂ)) = (⟨-z, y⟩ : ℂ) := by
    apply Complex.ext <;> simp only [Y, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.sub_re, Complex.ofReal_im, Complex.sub_im, sub_zero,
      zero_mul, Complex.mul_im, add_zero]
    · unfold z
      linear_combination symmetry f
    · unfold y
      ring
  have left : (0 : ℂ) - t = t • (-1 : ℂ) := by simp
  have right : (1 : ℂ) - t = (1 - t) • (1 : ℂ) := by simp
  simp only [EuclideanGeometry.angle, vsub_eq_sub, left, right]
  rw [angle_smul_right_of_pos _ _ ht, angle_smul_left_of_pos _ _ (sub_pos.mpr tx),
    ← angle_smul_left_of_pos _ _ hq, ← angle_smul_right_of_pos (1 : ℂ) _ hp, vec, vec']
  have len : ‖(⟨z, y⟩ : ℂ)‖ = ‖(⟨-z, y⟩ : ℂ)‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  rw [angle, angle, len]
  simp [Complex.inner]

end Bariz.Turkey.TST2023.P9
