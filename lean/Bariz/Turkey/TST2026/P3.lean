module

public import Mathlib.Analysis.Complex.Angle
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2026, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3804593p37635733)

## Restatement

The incircle of triangle $ABC$, with center $I$, touches $BC,CA,AB$ at
$D,E,F$, respectively. The circle through $A$ tangent to $BC$ at $D$ meets
$DF,DE$ again at $F_1,E_1$, respectively. Let $T=BF_1\cap CE_1$ and let $U$
be the second intersection of $(DBF_1)$ and $(DCE_1)$. Prove that
$\angle BTA=\angle CTU$.

## Solution

Use the complex plane with $D=0$, $I=i$ and $B=b<0<c=C$. This chooses the
inradius as the unit of length and $BC$ as the real axis. Write the circle
tangent at $D$ as $x^2+y^2=sy$. The incircle has the same form with $s=2$.

Tangency gives $y=bx$ on $DF$, so the circle through $D,B,F_1$ has
equation $x^2+y^2=bx+(s-1)y$. The analogous equation for $C$ gives
$U=(s-1)i$. The line $BF_1$ has equation
$sb(b-x)=(1+b^2-s)y$. Intersecting with its counterpart through $C$ and
writing $m=-bc$ gives
$$(m+1-s)T=-(b+c)(s-1)+msi.$$
At $s=2$ this gives $(m-1)A=-(b+c)+2mi$. Since $A$ is above the base,
$m>1$ and $\operatorname{Im} A>2$, hence $s>2$.

Subtracting the formulas gives $(m-1)(A-T)=(s-2)(b+c-mi-T)$.
Multiplying by $U-T$ and substituting the formula for $T$ again yields
$$(m-1)(A-T)(U-T)=(s-2)(b-T)(c-T).$$
Both real factors are positive. Complex multiplication by the same nonzero
number preserves angles, giving the desired ordinary angle equality. $\square$
-/

open Complex InnerProductGeometry
open scoped EuclideanGeometry

namespace Bariz.Turkey.TST2026.P3

/-- In coordinates D = 0, I = i, BC is the real axis.
The incircle is the case s = 2. -/
@[expose] public def On (s : ℝ) (Z : ℂ) : Prop := Z.re ^ 2 + Z.im ^ 2 = s * Z.im

/-- The radius to F is perpendicular to the tangent from b. -/
@[expose] public def Touch (b : ℝ) (F : ℂ) : Prop :=
  On 2 F ∧ F ≠ 0 ∧ (b - F.re) * F.re - F.im * (F.im - 1) = 0

/-- Z belongs to the line joining the real point b to F. -/
@[expose] public def Joins (b : ℝ) (F Z : ℂ) : Prop :=
  (b - Z.re) * F.im = (b - F.re) * Z.im

/-- A circle through the origin has equation x² + y² = ux + vy. -/
@[expose] public def Cyclic (b : ℝ) (G U : ℂ) : Prop :=
  ∃ u v : ℝ, b ^ 2 = u * b ∧ G.re ^ 2 + G.im ^ 2 = u * G.re + v * G.im ∧
    U.re ^ 2 + U.im ^ 2 = u * U.re + v * U.im

public structure Figure (b c s : ℝ) (A E F E₁ F₁ T U : ℂ) : Prop where
  left : b < 0
  right : 0 < c
  above : 0 < A.im
  incircle : Touch b F ∧ Touch c E
  sides : Joins b F A ∧ Joins c E A
  omega : On s A ∧ On s F₁ ∧ On s E₁
  secondF : F₁ ≠ 0 ∧ F₁.im * F.re = F.im * F₁.re
  secondE : E₁ ≠ 0 ∧ E₁.im * E.re = E.im * E₁.re
  meet : Joins b F₁ T ∧ Joins c E₁ T
  other : U ≠ 0 ∧ Cyclic b F₁ U ∧ Cyclic c E₁ U

variable {b c s m : ℝ} {A E F E₁ F₁ G T U W : ℂ}

lemma slope (h : Touch b F) : F.im = b * F.re := by
  obtain ⟨onF, _, perp⟩ := h
  unfold On at onF
  linarith

lemma nonzero_re (ne : F ≠ 0) (hf : F.im = b * F.re) : F.re ≠ 0 := by
  intro eq
  apply ne
  apply Complex.ext <;> simp [eq, hf]

lemma chord (h : Touch b F) (eq : G.im * F.re = F.im * G.re) : G.im = b * G.re := by
  apply mul_right_cancel₀ (nonzero_re h.2.1 (slope h))
  rw [eq, slope h]
  ring

/-- The line through b and the second point of slope b on the circle. -/
lemma secant (hb : b ≠ 0) (ne : G ≠ 0) (onG : On s G) (hg : G.im = b * G.re)
    (line : Joins b G W) : s * b * (b - W.re) = (1 + b ^ 2 - s) * W.im := by
  have hx := nonzero_re ne hg
  unfold On at onG
  unfold Joins at line
  rw [hg] at onG line
  have eq : (1 + b ^ 2) * G.re = s * b := by
    apply mul_right_cancel₀ hx
    linear_combination onG
  apply mul_left_cancel₀ hb
  rw [← eq]
  linear_combination (1 + b ^ 2) * line - W.im * eq

/-- Both circles through D have the same vertical coefficient. -/
lemma second_circle (hb : b ≠ 0) (ne : G ≠ 0) (onG : On s G)
    (hg : G.im = b * G.re) (cyc : Cyclic b G U) :
    U.re ^ 2 + U.im ^ 2 = b * U.re + (s - 1) * U.im := by
  obtain ⟨u, v, hu, hv, eq⟩ := cyc
  rw [sq] at hu
  have e := mul_right_cancel₀ hb hu
  subst u
  have nz : G.im ≠ 0 := hg.symm ▸ mul_ne_zero hb (nonzero_re ne hg)
  have ev : v = s - 1 := by
    apply mul_right_cancel₀ nz
    unfold On at onG
    linear_combination onG - hv + hg
  rwa [ev] at eq

lemma vertical (h : Figure b c s A E F E₁ F₁ T U) : U = ↑(s - 1) * I := by
  have l := second_circle h.left.ne h.secondF.1 h.omega.2.1
    (chord h.incircle.1 h.secondF.2) h.other.2.1
  have r := second_circle h.right.ne' h.secondE.1 h.omega.2.2
    (chord h.incircle.2 h.secondE.2) h.other.2.2
  have x : U.re = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (h.left.trans h.right).ne)
    linear_combination r - l
  have nz : U.im ≠ 0 := fun e => h.other.1 (Complex.ext x e)
  have y : U.im = s - 1 := by
    rw [x] at l
    apply mul_right_cancel₀ nz
    linarith
  apply Complex.ext <;> simp [x, y]

/-- Simultaneously solve for A (s = 2) and T (the given circle). -/
lemma intersection (ne : b ≠ c) (hs : s ≠ 0) (hm : m = -(b * c))
    (left : s * b * (b - W.re) = (1 + b ^ 2 - s) * W.im)
    (right : s * c * (c - W.re) = (1 + c ^ 2 - s) * W.im) :
    (m + 1 - s) * W.im = m * s ∧
      (↑(m + 1 - s) : ℂ) * W = -↑(b + c) * ↑(s - 1) + ↑(m * s) * I := by
  subst m
  have y : (-(b * c) + 1 - s) * W.im = -(b * c) * s := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
    linear_combination c * left - b * right
  have e : s * W.re = (b + c) * (s - W.im) := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
    linear_combination right - left
  refine ⟨y, Complex.ext ?_ ?_⟩
  · have x : (-(b * c) + 1 - s) * W.re = -(b + c) * (s - 1) := by
      apply mul_left_cancel₀ hs
      linear_combination (-(b * c) + 1 - s) * e - (b + c) * y
    simpa using x
  · simpa using y

/-- The two intersection formulas imply the isogonality identity. -/
lemma product (hm : m = -(b * c))
    (ha : (↑(m + 1 - 2) : ℂ) * A = -↑(b + c) * ↑((2 : ℝ) - 1) + ↑(m * 2) * I)
    (ht : (↑(m + 1 - s) : ℂ) * T = -↑(b + c) * ↑(s - 1) + ↑(m * s) * I)
    (hu : U = ↑(s - 1) * I) :
    (m - 1) • ((A - T) * (U - T)) = (s - 2) • (((b : ℂ) - T) * ((c : ℂ) - T)) := by
  subst U
  rw [real_smul, real_smul]
  push_cast at ha ht ⊢
  have first : (↑m - 1) * (A - T) = (↑s - 2) * (↑b + ↑c - ↑m * I - T) := by
    linear_combination ha - ht
  rw [← mul_assoc, first, mul_assoc]
  congr 1
  have e : (m : ℂ) = -(↑b * ↑c) := by exact_mod_cast hm
  linear_combination I * ht + ↑m * I_sq - e

lemma equal_angles {a b c u : ℂ} {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    (nb : b ≠ 0) (nc : c ≠ 0) (eq : r • (a * u) = t • (b * c)) :
    angle b a = angle c u := by
  have na : a ≠ 0 := by
    intro e
    rw [e, zero_mul, smul_zero] at eq
    exact (smul_ne_zero ht.ne' (mul_ne_zero nb nc)) eq.symm
  calc
    angle b a = angle (b * c) (a * c) := (angle_mul_right nc _ _).symm
    _ = angle (t • (b * c)) (a * c) := (angle_smul_left_of_pos _ _ ht).symm
    _ = angle (a * c) (a * u) := by
      rw [← eq, angle_smul_left_of_pos _ _ hr, angle_comm]
    _ = angle c u := angle_mul_left na _ _

public theorem solution (h : Figure b c s A E F E₁ F₁ T U) : ∠ (b : ℂ) T A = ∠ (c : ℂ) T U := by
  let m := -(b * c)
  have hm : 0 < m := neg_pos.mpr (mul_neg_of_neg_of_pos h.left h.right)
  have ne := (h.left.trans h.right).ne
  obtain ⟨ya, ha⟩ := intersection ne (by norm_num : (2 : ℝ) ≠ 0) (rfl : m = -(b * c))
    (secant h.left.ne h.incircle.1.2.1 h.incircle.1.1 (slope h.incircle.1) h.sides.1)
    (secant h.right.ne' h.incircle.2.2.1 h.incircle.2.1 (slope h.incircle.2) h.sides.2)
  have pos : 0 < m - 1 := by
    by_contra! le
    nlinarith [h.above]
  have high : 2 < A.im := by
    by_contra! le
    nlinarith
  have hs : 2 < s := by
    have circle := h.omega.1
    unfold On at circle
    nlinarith [sq_nonneg A.re]
  obtain ⟨yt, ht⟩ := intersection ne (by linarith : s ≠ 0) (rfl : m = -(b * c))
    (secant h.left.ne h.secondF.1 h.omega.2.1 (chord h.incircle.1 h.secondF.2) h.meet.1)
    (secant h.right.ne' h.secondE.1 h.omega.2.2 (chord h.incircle.2 h.secondE.2) h.meet.2)
  have off (r : ℝ) : (r : ℂ) - T ≠ 0 := by
    intro eq
    have z : T.im = 0 := by rw [← sub_eq_zero.mp eq]; rfl
    rw [z, mul_zero] at yt
    exact (mul_pos hm (by linarith : 0 < s)).ne yt
  exact equal_angles pos (sub_pos.mpr hs) (off b) (off c) (product rfl ha ht (vertical h))

end Bariz.Turkey.TST2026.P3
