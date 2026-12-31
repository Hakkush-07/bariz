module

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Turkey EGMO Team Selection Test 2024, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3254487p29882976)

## Restatement

Let $I$ be the incenter of triangle $ABC$. The line $BI$ meets $AC$ at $E$
and the circumcircle again at $M$. Similarly, $CI$ meets $AB$ at $F$ and
the circumcircle again at $N$. Let the circles $(BFI)$ and $(CEI)$ meet
again at $K$. Prove that $BN,CM,AK$ are concurrent if $\angle A\ne60^\circ$
and parallel if $\angle A=60^\circ$.

## Solution

The original statement omits the case $\angle A=60^\circ$, when the three
lines are parallel. We prove both cases together.

Use trilinear coordinates $(z,x,y)$ with respect to $ABC$. Thus the
barycentric coordinates are $(az,bx,cy)$, where $a=BC,b=CA,c=AB$. Put
$$
S=az+bx+cy,\qquad H=axy+byz+czx.
$$
The circumcircle has equation $H=0$, and any circle has equation
$H=(lz+mx+ny)S$. Indeed, in barycentric coordinates the circumcircle
equation is $\sum_{\rm cyc}a^2(bx)(cy)=0$. Dividing by $abc$ gives $H=0$,
and the difference of two circle equations in Cartesian coordinates is linear.

Now $I=(1,1,1)$, $E=(1,0,1)$ and $F=(1,1,0)$. Substitution in $H=0$ gives
$$
M=(1,-b/(a+c),1),\qquad N=(1,1,-c/(a+b)).
$$
Thus $BN$ and $CM$ meet at $X=(1,-b/(a+c),-c/(a+b))$.

Let $K=(z,x,y)$. Substituting $B,F,I$ and $C,E,I$ in the circle equation
gives, respectively,
$$
\frac HS=\frac{cz+(a+b-c)y}{a+b}
        =\frac{bz+(a+c-b)x}{a+c}.
$$
Write this common value as $z+v$. Then
$$
x=z+\frac{a+c}{a+c-b}v,\qquad y=z+\frac{a+b}{a+b-c}v.
$$
Since $K\ne I$, we have $v\ne 0$. Substituting back in $H=(z+v)S$ and
canceling $av$ gives
$$
(a+b-c)(a+c-b)z+(a^2-b^2-c^2+bc)v=0.
$$
Consequently, multiplying $c(a+c)x-b(a+b)y$ by $(a+b-c)(a+c-b)$ gives
$(c-b)(a+b+c)$ times the left hand side above. Thus $c(a+c)x=b(a+b)y$,
which says exactly that $A,K,X$ are collinear.

Finally,
$$
S(X)=\frac{(a+b+c)(a^2-b^2-c^2+bc)}{(a+b)(a+c)}.
$$
By the cosine rule this vanishes exactly when $\angle A=60^\circ$.
In that case the common point is at infinity. $\square$
-/

namespace Bariz.Turkey.GTST2024.P1

/-- Homogeneous trilinear coordinates. -/
public structure Point where
  z : ℝ
  x : ℝ
  y : ℝ

@[expose] public def A : Point := ⟨1, 0, 0⟩
@[expose] public def B : Point := ⟨0, 1, 0⟩
@[expose] public def C : Point := ⟨0, 0, 1⟩
@[expose] public def I : Point := ⟨1, 1, 1⟩
@[expose] public def E : Point := ⟨1, 0, 1⟩
@[expose] public def F : Point := ⟨1, 1, 0⟩

@[expose] public def line (U V W : Point) : Prop :=
  U.z * (V.x * W.y - V.y * W.x) + U.x * (V.y * W.z - V.z * W.y) +
    U.y * (V.z * W.x - V.x * W.z) = 0

@[expose] public def S (a b c : ℝ) (W : Point) := a * W.z + b * W.x + c * W.y
@[expose] public def H (a b c : ℝ) (W : Point) :=
  a * W.x * W.y + b * W.y * W.z + c * W.z * W.x

@[expose] public def cyclic (a b c : ℝ) (U V W K : Point) :=
  ∃ l m n : ℝ, ∀ P ∈ ({U, V, W, K} : Set Point), H a b c P = S l m n P * S a b c P

/-- The second points on BI and CI are normalized to z = 1. Only B and C,
respectively, have z = 0 on these lines. -/
public structure Figure (a b c m n : ℝ) (K : Point) : Prop where
  positive : 0 < a ∧ 0 < b ∧ 0 < c
  triangle : b < a + c ∧ c < a + b ∧ a < b + c
  onM : H a b c ⟨1, m, 1⟩ = 0
  onN : H a b c ⟨1, 1, n⟩ = 0
  finiteK : S a b c K ≠ 0
  second : ¬(K.x = K.z ∧ K.y = K.z)
  firstCircle : cyclic a b c B F I K
  secondCircle : cyclic a b c C E I K

variable {a b c m n : ℝ} {K : Point}

lemma circle_equations (h : Figure a b c m n K) :
    ∃ v : ℝ, H a b c K = (K.z + v) * S a b c K ∧
      (a + c - b) * (K.x - K.z) = (a + c) * v ∧
      (a + b - c) * (K.y - K.z) = (a + b) * v := by
  obtain ⟨ha, hb, hc⟩ := h.positive
  obtain ⟨l, r, s, first⟩ := h.firstCircle
  obtain ⟨u, t, w, second⟩ := h.secondCircle
  have B₁ := first B (by simp)
  have F₁ := first F (by simp)
  have I₁ := first I (by simp)
  have C₂ := second C (by simp)
  have E₂ := second E (by simp)
  have I₂ := second I (by simp)
  simp only [H, S, B, C, E, F, I, mul_zero, mul_one, zero_add, add_zero] at B₁ F₁ I₁ C₂ E₂ I₂
  have r0 : r = 0 := (mul_eq_zero.mp B₁.symm).resolve_right hb.ne'
  have w0 : w = 0 := (mul_eq_zero.mp C₂.symm).resolve_right hc.ne'
  subst r w
  have sum : 0 < a + b + c := by linarith
  have s₁ : l + s = 1 := by
    apply mul_right_cancel₀ sum.ne'
    linear_combination -I₁
  have s₂ : u + t = 1 := by
    apply mul_right_cancel₀ sum.ne'
    linear_combination -I₂
  have k₁ := first K (by simp)
  have k₂ := second K (by simp)
  have same := mul_right_cancel₀ h.finiteK (k₁.symm.trans k₂)
  unfold S at same
  refine ⟨S l 0 s K - K.z, by rwa [add_sub_cancel], ?_, ?_⟩
  · unfold S
    linear_combination -(a + c) * same + (K.z - K.x) * E₂ - (a + c) * K.x * s₂
  · unfold S
    linear_combination (K.z - K.y) * F₁ - (a + b) * K.y * s₁

/-- Remove the known intersection I from the quadratic on the radical axis. -/
lemma direction (h : Figure a b c m n K) : c * (a + c) * K.x = b * (a + b) * K.y := by
  obtain ⟨ha, _, _⟩ := h.positive
  have hp := sub_pos.mpr h.triangle.1
  have hq := sub_pos.mpr h.triangle.2.1
  obtain ⟨v, circle, X, Y⟩ := circle_equations h
  have hv : v ≠ 0 := by
    rintro rfl
    rw [mul_zero] at X Y
    exact h.second ⟨sub_eq_zero.mp ((mul_eq_zero.mp X).resolve_left hp.ne'),
      sub_eq_zero.mp ((mul_eq_zero.mp Y).resolve_left hq.ne')⟩
  have hx : K.x = K.z + (a + c) * v / (a + c - b) := by
    rw [← X, mul_div_cancel_left₀ _ hp.ne', add_sub_cancel]
  have hy : K.y = K.z + (a + b) * v / (a + b - c) := by
    rw [← Y, mul_div_cancel_left₀ _ hq.ne', add_sub_cancel]
  unfold H S at circle
  rw [hx, hy] at circle ⊢
  field_simp at circle ⊢
  have eq : (a + b - c) * (a + c - b) * K.z + (a ^ 2 - b ^ 2 - c ^ 2 + b * c) * v = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero ha.ne' hv)
    linear_combination circle
  linear_combination (c - b) * (a + b + c) * eq

@[expose] public def common (m n : ℝ) (K X : Point) :=
  line B ⟨1, 1, n⟩ X ∧ line C ⟨1, m, 1⟩ X ∧ line A K X

/-- Projective concurrence always holds. The intersection is finite precisely
when the angle at A is not 60 degrees. -/
public theorem solution (h : Figure a b c m n K) :
    common m n K ⟨1, m, n⟩ ∧
    ((∃ X, S a b c X ≠ 0 ∧ common m n K X) ↔ a ^ 2 - b ^ 2 - c ^ 2 + b * c ≠ 0) := by
  obtain ⟨ha, hb, hc⟩ := h.positive
  have hm := h.onM
  have hn := h.onN
  unfold H at hm hn
  have nz : (a + b) * (a + c) ≠ 0 := mul_ne_zero (by linarith) (by linarith)
  have through : common m n K ⟨1, m, n⟩ := by
    simp only [common, line, A, B, C, mul_zero, zero_mul, mul_one, one_mul,
      add_zero, sub_self, true_and]
    apply mul_left_cancel₀ nz
    linear_combination (a + c) * K.x * hn - (a + b) * K.y * hm - direction h
  have sum : (a + b) * (a + c) * S a b c ⟨1, m, n⟩ =
      (a + b + c) * (a ^ 2 - b ^ 2 - c ^ 2 + b * c) := by
    unfold S
    linear_combination (a + b) * b * hm + (a + c) * c * hn
  refine ⟨through, ?_⟩
  constructor
  · rintro ⟨X, finite, hB, hC, _⟩ zero
    simp only [line, B, C, zero_mul, one_mul, zero_add, add_zero] at hB hC
    rw [zero, mul_zero] at sum
    have eq := (mul_eq_zero.mp sum).resolve_left nz
    apply finite
    unfold S at eq ⊢
    linear_combination X.z * eq + b * hC - c * hB
  · intro ne
    refine ⟨_, ?_, through⟩
    intro zero
    rw [zero, mul_zero] at sum
    exact mul_ne_zero (show a + b + c ≠ 0 by linarith) ne sum.symm

end Bariz.Turkey.GTST2024.P1
