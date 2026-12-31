module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2012, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h471784p2641339)

## Restatement

The incircle of triangle $ABC$ touches $BC,CA,AB$ at $D,E,F$, respectively.
A circle $\omega$ through $A$ tangent to $BC$ at $D$ meets the segments
$BF,CE$ at $K,L$, respectively. The line through $E$ parallel to $DL$
and the line through $F$ parallel to $DK$ meet at $P$.

Let $R_1,R_2,R_3,R_4$ be the circumradii of triangles $AFD,AED,FPD,EPD$,
respectively. Prove that $R_1R_4=R_2R_3$.

## Solution

Put $D$ at the origin and $BC$ on the horizontal axis. Write $i,w$ for
the diameters of the incircle and $\omega$. For any point $X$ on $\omega$
of height $y$, we have $DX^2=wy$. Its power with respect to the incircle
is thus $(w-i)y$. Applying this to $K$ and $A$ gives
$$
\frac{FK^2}{DK^2}=\frac{FA^2}{DA^2}=\frac{w-i}{w}.
$$

Since $PF\parallel DK$, the sine of $\angle PFD$ equals that of
$\angle KDF$. Hence the sine law in $KDF$ gives
$$
\frac{\sin\angle PFD}{\sin\angle AFD}=\frac{FK}{DK}=\frac{FA}{DA}.
$$
Applying the sine law in $FPD$ and $AFD$, we obtain
$$
\frac{R_3}{R_1}=\frac{PD}{FA}.
$$
Similarly $R_4/R_2=PD/EA$. Since $EA=FA$, we are done. $\square$
-/

namespace Bariz.Turkey.TST2012.P4

/-- Squared distance to D and twice the signed area of DXY. -/
@[expose] public def sq (X : ℝ × ℝ) : ℝ := X.1 ^ 2 + X.2 ^ 2

@[expose] public def area (X Y : ℝ × ℝ) : ℝ := X.1 * Y.2 - X.2 * Y.1

/-- The usual formula R = abc/(4Δ) for triangle DXY. -/
@[expose] public def Radius (X Y : ℝ × ℝ) (r : ℝ) : Prop :=
  0 < r ∧ area X Y ≠ 0 ∧
    4 * r ^ 2 * area X Y ^ 2 = sq X * sq Y * sq (X - Y)

/-- AF is tangent to the incircle at F, K lies on AF and ω, and FP is parallel to DK. -/
public structure Side (A F K P : ℝ × ℝ) (i w : ℝ) : Prop where
  contact : sq F = i * F.2
  tangent : 2 * F.1 * (A.1 - F.1) + (2 * F.2 - i) * (A.2 - F.2) = 0
  circle : sq K = w * K.2
  line : ∃ s : ℝ, K = (F.1 + s * (A.1 - F.1), F.2 + s * (A.2 - F.2))
  parallel : ∃ t : ℝ, P = (F.1 + t * K.1, F.2 + t * K.2)

variable {A E F K L P : ℝ × ℝ} {i w r R : ℝ}

private lemma power (h : Side A F K P i w) (a : sq A = w * A.2) :
    sq (A - F) = (w - i) * A.2 := by
  have f := h.contact
  simp only [sq, Prod.fst_sub, Prod.snd_sub] at a f ⊢
  linear_combination a - f - h.tangent

private lemma ratio (h : Side A F K P i w) (a : sq A = w * A.2)
    (ne : w ≠ i) (hr : Radius A F r) (hR : Radius P F R) :
    R ^ 2 * sq (A - F) = r ^ 2 * sq P := by
  obtain ⟨s, hs⟩ := h.line
  obtain ⟨t, ht⟩ := h.parallel
  have scale : sq K = s ^ 2 * sq A := by
    have p : (w - i) * K.2 = s ^ 2 * sq (A - F) := by
      have k := h.circle
      have f := h.contact
      rw [hs] at k ⊢
      simp only [sq, Prod.fst_sub, Prod.snd_sub] at k f ⊢
      linear_combination -k + f + s * h.tangent
    rw [power h a] at p
    rw [h.circle, a]
    apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
    linear_combination w * p
  have length : sq (P - F) = (t * s) ^ 2 * sq A := by
    rw [mul_pow, mul_assoc, ← scale, ht]
    simp only [sq, Prod.fst_sub, Prod.snd_sub]
    ring
  have det : area P F = t * s * area A F := by
    rw [ht, hs]
    unfold area
    ring
  have fac := hR.2.1
  rw [det] at fac
  have eq := hR.2.2
  rw [det, length, mul_pow] at eq
  have red : 4 * R ^ 2 * area A F ^ 2 = sq P * sq F * sq A := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (left_ne_zero_of_mul fac))
    linear_combination eq
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) (pow_ne_zero 2 hr.2.1))
  linear_combination sq (A - F) * red - sq P * hr.2.2

public theorem solution {R₁ R₂ R₃ R₄ : ℝ}
    (a : sq A = w * A.2) (ha : 0 < A.2)
    (f : Side A F K P i w) (e : Side A E L P i w)
    (h₁ : Radius A F R₁) (h₂ : Radius A E R₂)
    (h₃ : Radius P F R₃) (h₄ : Radius P E R₄) :
    R₁ * R₄ = R₂ * R₃ := by
  have ne : w ≠ i := by
    intro h
    have radius := h₁.2.2
    rw [power f a, h, sub_self, zero_mul, mul_zero] at radius
    exact (mul_pos (mul_pos (by norm_num) (pow_pos h₁.1 2))
      (sq_pos_of_ne_zero h₁.2.1)).ne' radius
  have sqeq : (R₁ * R₄) ^ 2 = (R₂ * R₃) ^ 2 := by
    have hf := ratio f a ne h₁ h₃
    have he := ratio e a ne h₂ h₄
    rw [power f a] at hf
    rw [power e a] at he
    apply mul_left_cancel₀ (mul_ne_zero (sub_ne_zero.mpr ne) ha.ne')
    linear_combination R₁ ^ 2 * he - R₂ ^ 2 * hf
  have pos := add_pos (mul_pos h₁.1 h₄.1) (mul_pos h₂.1 h₃.1)
  apply mul_left_cancel₀ pos.ne'
  linear_combination sqeq

end Bariz.Turkey.TST2012.P4
