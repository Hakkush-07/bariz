module

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2021, Problem 7

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2570821p22067952)

## Restatement

Let $ABC$ be a triangle with incenter $I$ and circumcircle $\omega$.
Let $M_A$ be the second intersection of the exterior angle bisector at
$A$ with $\omega$. In the case of tangency, take $A$ as the repeated
intersection. Let $IM_A$ meet $(IBC)$ again at $T_A$. Define $T_B,T_C$
cyclically. Prove that the circumradius of $T_AT_BT_C$ is twice that
of $ABC$.

## Solution

Let $X,Y,Z$ be the excenters opposite $A,B,C$. Then $I$ is the
orthocenter of $XYZ$, with feet $A,B,C$. In particular $\omega$ is
the nine-point circle of $XYZ$. The midpoint of $YZ$ therefore lies
on $\omega$ and on the exterior bisector at $A$, so it is $M_A$.
This includes the case $AB=AC$, when $M_A=A$.

Since $\angle IBX=\angle ICX=90^\circ$, the circle $(IBC)$ has
diameter $IX$. Thus $T_A$ is the foot from $X$ to $IM_A$.
We claim that $T_A$ lies on $(XYZ)$.

Indeed, take $I$ as origin and write $O$ for the circumcenter of $XYZ$.
In vector notation $2O=X+Y+Z$, so $2O-X=2M_A$ lies on $IM_A$.
But $2O-X$ is the antipode of $X$, proving the claim.

The same argument applies cyclically. The three points are distinct,
since if $T_A=T_B$ then $IM_A=IM_B$ would be both parallel and
perpendicular to $XY$. Hence $(T_AT_BT_C)=(XYZ)$, which has twice
the radius of its nine-point circle. $\square$
-/

namespace Bariz.Turkey.TST2021.P7

public abbrev Point := ℝ × ℝ

@[expose] public noncomputable def dot (u v : Point) := u.1 * v.1 + u.2 * v.2

@[expose] public noncomputable def sq (P O : Point) := dot (P - O) (P - O)

/-- The origin I is the orthocenter of the excentral triangle XYZ.
A is the foot of the altitude IX on YZ. -/
@[expose] public def Foot (X Y Z A : Point) : Prop :=
  dot X (Y - Z) = 0 ∧ dot A (Y - Z) = 0 ∧ ∃ s : ℝ, A = Y + s • (Z - Y)

/-- (IBC) has diameter IX and the midpoint of YZ is on IM_A. -/
@[expose] public def Second (X Y Z T : Point) : Prop :=
  dot (T - X) T = 0 ∧ T ≠ 0 ∧ ∃ t : ℝ, T = t • (Y + Z)

variable {X Y Z A B C T U V : Point}

private noncomputable def center (X Y Z : Point) : Point :=
  (1 / 2 : ℝ) • (X + Y + Z)

private lemma cyclic (X Y Z : Point) : center X Y Z = center Y Z X := by
  unfold center
  rw [add_assoc, add_comm X]

/-- The antipode of X is Y+Z. -/
private lemma on_circle (t : Second X Y Z T) :
    sq T (center X Y Z) = sq X (center X Y Z) := by
  obtain ⟨perp, ne, s, e⟩ := t
  have nz : s ≠ 0 := by rintro rfl; apply ne; rw [e]; ext <;> simp
  have h : dot (T - X) (Y + Z) = 0 := by
    apply mul_left_cancel₀ nz
    rw [mul_zero]
    have h : dot (T - X) (s • (Y + Z)) = 0 := by rw [← e, perp]
    simp only [dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h ⊢
    linear_combination h
  simp [center, sq, dot] at h perp ⊢
  linear_combination perp - h

/-- The feet are on the circle of half the radius. -/
private lemma half_radius (h : Foot X Y Z A) :
    4 * sq A ((1 / 2 : ℝ) • center X Y Z) = sq X (center X Y Z) := by
  obtain ⟨hx, ha, s, e⟩ := h
  have hv : dot ((2 : ℝ) • A - X) ((2 : ℝ) • A - (Y + Z)) = 0 := by
    have eq : (2 : ℝ) • A - (Y + Z) = (1 - 2 * s) • (Y - Z) := by
      rw [e]
      ext <;> simp <;> ring
    rw [eq]
    simp [dot] at hx ha ⊢
    linear_combination (1 - 2 * s) * (2 * ha - hx)
  simp [center, sq, dot] at hv ⊢
  linear_combination hv

private lemma distinct (t : Second X Y Z T) (u : Second Y Z X U) (ne : X ≠ Y) :
    T ≠ U := by
  rintro rfl
  obtain ⟨hx, _, s, hs⟩ := t
  obtain ⟨hy, nz, r, hr⟩ := u
  have hp : dot (X - Y) T = 0 := by
    simp [dot] at hx hy ⊢
    linear_combination hy - hx
  have orth {a : ℝ} {W : Point} (e : T = a • W) : dot (X - Y) W = 0 := by
    have ha : a ≠ 0 := by rintro rfl; apply nz; rw [e]; ext <;> simp
    apply mul_left_cancel₀ ha
    rw [mul_zero]
    rw [e] at hp
    simp only [dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hp ⊢
    linear_combination hp
  have h₁ := orth hs
  have h₂ := orth hr
  have z : (X.1 - Y.1) ^ 2 + (X.2 - Y.2) ^ 2 = 0 := by
    simp [dot] at h₁ h₂
    linear_combination h₂ - h₁
  apply ne
  rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _),
    sq_eq_zero_iff, sq_eq_zero_iff, sub_eq_zero, sub_eq_zero] at z
  exact Prod.ext z.1 z.2

/-- O is the common center for X,Y,Z and T,U,V. Its midpoint with I
is the circumcenter of ABC. The squared radii have ratio four. -/
public theorem solution
    (xy : X ≠ Y) (yz : Y ≠ Z) (zx : Z ≠ X)
    (a : Foot X Y Z A) (b : Foot Y Z X B) (c : Foot Z X Y C)
    (t : Second X Y Z T) (u : Second Y Z X U) (v : Second Z X Y V) :
    T ≠ U ∧ U ≠ V ∧ V ≠ T ∧ ∃ O : Point,
      let H := (1 / 2 : ℝ) • O
      sq B H = sq A H ∧ sq C H = sq A H ∧
      sq T O = 4 * sq A H ∧ sq U O = 4 * sq A H ∧ sq V O = 4 * sq A H := by
  refine ⟨distinct t u xy, distinct u v yz, distinct v t zx, center X Y Z, ?_⟩
  have eq {P Q R : Point} (h : dot R (P - Q) = 0) :
      sq P (center P Q R) = sq Q (center P Q R) := by
    simp [center, sq, dot] at h ⊢
    linear_combination -h
  have h₁ := eq c.1
  have h₂ := eq a.1
  have ha := half_radius a
  have hb := half_radius b
  have hc := half_radius c
  have ht := on_circle t
  have hu := on_circle u
  have hv := on_circle v
  rw [← cyclic X Y Z] at hb hu h₂
  rw [cyclic Z X Y] at hc hv
  dsimp only
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

end Bariz.Turkey.TST2021.P7
