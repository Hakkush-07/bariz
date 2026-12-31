module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Sphere.Tangent

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-!
# Turkey Mathematical Olympiad 2023, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3221906p29483129)

## Restatement

Let $ABC$ be a triangle with circumcenter $O$ and let $P$ be an interior
point. The circle $\omega_A$ is internally tangent to $(BPC)$ at $P$ and
to $(ABC)$ at $A_1$. The circle $\Gamma_A$ is externally tangent to $(BPC)$
at $P$ and internally tangent to $(ABC)$ at $A_2$. Define $B_1,B_2,C_1,C_2$
similarly. Prove that $A_1A_2,B_1B_2,C_1C_2$ pass through a common point
on $OP$ if $P\ne O$, and through $O$ if $P=O$.

## Solution

In fact, the choice of the auxiliary circle $(BPC)$ does not matter.
We show that $A_1A_2$ passes through the point $Q$ given by
$$
\overrightarrow{OQ}=\frac{2R^2}{R^2+OP^2}\overrightarrow{OP},
$$
where $R$ is the circumradius.

Take $O$ as origin and denote the position vectors of $P,A_1,A_2$ by
$p,a,b$. Let $u,v$ be the centers of $\omega_A,\Gamma_A$. By tangency,
$u=\lambda a$ and $v=\mu b$. Since $\omega_A$ passes through $P$ and $A_1$,
$$
|p-u|^2=|a-u|^2,\qquad
2R^2\lambda=R^2-|p|^2+2p\cdot u.
$$
Similarly $2R^2\mu=R^2-|p|^2+2p\cdot v$.

The tangencies at $P$ give $p=(1-t)u+tv$ for some $t$. Taking the same
linear combination of the two identities gives
$$
(1-t)\lambda+t\mu=\frac{R^2+|p|^2}{2R^2}.
$$
Thus dividing $p=(1-t)\lambda a+t\mu b$ by the sum of its coefficients
gives the position vector of $Q$, proving $Q\in A_1A_2$. The same argument
applies to the other two lines. $\square$
-/

open EuclideanGeometry
open scoped Affine RealInnerProductSpace

namespace Bariz.Turkey.MO2023.P2

public abbrev Point := EuclideanSpace ℝ (Fin 2)

/-- Any auxiliary circle σ through P can be used. Internal tangency at P
is allowed in either order. -/
@[expose] public def Contacts (Ω : Sphere Point) (P X Y : Point) : Prop :=
  ∃ σ ω Γ : Sphere Point, 0 < σ.radius ∧
    (ω.IsIntTangentAt σ P ∨ σ.IsIntTangentAt ω P) ∧ Γ.IsExtTangentAt σ P ∧
    ω.IsIntTangentAt Ω X ∧ Γ.IsIntTangentAt Ω Y

variable {Ω ω Γ : Sphere Point} {P X Y : Point}

lemma center (touch : ω.IsIntTangentAt Ω X) (hp : P ∈ ω) :
    ∃ a : ℝ, ω.center - Ω.center = a • (X - Ω.center) ∧
      2 * Ω.radius ^ 2 * a = Ω.radius ^ 2 - ⟪P - Ω.center, P - Ω.center⟫ +
        2 * ⟪P - Ω.center, ω.center - Ω.center⟫ := by
  obtain ⟨a, ha⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp touch.wbtw.mem_affineSpan
  have eq : ω.center - Ω.center = a • (X - Ω.center) := by
    rw [← ha, AffineMap.lineMap_apply_module]
    module
  refine ⟨a, eq, ?_⟩
  have rr : ⟪X - Ω.center, X - Ω.center⟫ = Ω.radius ^ 2 := by
    rw [real_inner_self_eq_norm_sq, ← dist_eq_norm, mem_sphere.mp touch.mem_right]
  have dist_sq (W : Point) : dist W ω.center ^ 2 =
      ⟪W - Ω.center, W - Ω.center⟫ - 2 * ⟪W - Ω.center, ω.center - Ω.center⟫ +
      ⟪ω.center - Ω.center, ω.center - Ω.center⟫ := by
    rw [dist_eq_norm, ← sub_sub_sub_cancel_right W ω.center Ω.center,
      ← real_inner_self_eq_norm_sq, inner_sub_left,
      inner_sub_right _ (W - Ω.center) (ω.center - Ω.center),
      inner_sub_right _ (W - Ω.center) (ω.center - Ω.center),
      real_inner_comm (ω.center - Ω.center) (W - Ω.center)]
    ring
  have same := congrArg (fun x : ℝ => x ^ 2)
    (dist_center_eq_dist_center_of_mem_sphere hp touch.mem_left)
  change dist P ω.center ^ 2 = dist X ω.center ^ 2 at same
  rw [dist_sq, dist_sq, eq] at same
  simp only [real_inner_smul_right, rr] at same
  rw [eq, real_inner_smul_right]
  linarith

noncomputable def weight (Ω : Sphere Point) (P : Point) : ℝ :=
  (Ω.radius ^ 2 + ⟪P - Ω.center, P - Ω.center⟫) / (2 * Ω.radius ^ 2)

noncomputable def Q (Ω : Sphere Point) (P : Point) : Point :=
  Ω.center + (weight Ω P)⁻¹ • (P - Ω.center)

/-- Normalizing the affine combination of the two centers gives a point
of the chord independent of those centers. -/
lemma chord (hr : 0 < Ω.radius) (contacts : Contacts Ω P X Y) :
    Q Ω P ∈ line[ℝ, X, Y] := by
  obtain ⟨σ, ω, Γ, pos, hω, hΓ, tx, ty⟩ := contacts
  have between : Wbtw ℝ ω.center P Γ.center := by
    rcases hω with inside | outside
    · exact hΓ.wbtw.symm.trans_left_right inside.wbtw
    · have ne : σ.center ≠ P := by
        intro eq
        have h := outside.mem_left
        rw [← eq, Sphere.center_mem_iff] at h
        exact pos.ne' h
      exact outside.wbtw.trans_expand_right hΓ.wbtw.symm ne
  have pw : P ∈ ω := hω.elim (·.mem_left) (·.mem_right)
  obtain ⟨a, u, ea⟩ := center tx pw
  obtain ⟨b, v, eb⟩ := center ty hΓ.mem_left
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp between.mem_affineSpan
  have vec : P - Ω.center = (1 - t) • (ω.center - Ω.center) + t • (Γ.center - Ω.center) := by
    rw [← ht, AffineMap.lineMap_apply_module]
    module
  have dot := congrArg (fun w => ⟪P - Ω.center, w⟫) vec
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right] at dot
  have scale : (1 - t) * a + t * b = weight Ω P := by
    unfold weight
    apply (eq_div_iff (by positivity : 2 * Ω.radius ^ 2 ≠ 0)).mpr
    linear_combination (1 - t) * ea + t * eb - 2 * dot
  have nz : weight Ω P ≠ 0 := by
    rw [weight, real_inner_self_eq_norm_sq]
    positivity
  rw [u, v] at vec
  apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
  refine ⟨t * b / weight Ω P, ?_⟩
  rw [AffineMap.lineMap_apply_module, Q, vec]
  apply sub_right_injective (b := Ω.center)
  dsimp only
  rw [show Ω.center - ((1 - t * b / weight Ω P) • X + (t * b / weight Ω P) • Y) =
      (1 - t * b / weight Ω P) • (Ω.center - X) +
        (t * b / weight Ω P) • (Ω.center - Y) by module]
  have ea' : 1 - t * b / weight Ω P = ((1 - t) * a) / weight Ω P := by
    rw [← sub_eq_zero, sub_sub, ← add_div, add_comm (t * b), scale, div_self nz, sub_self]
  rw [ea', div_eq_mul_inv, div_eq_mul_inv]
  module

public theorem solution {A₁ A₂ B₁ B₂ C₁ C₂ : Point} (hr : 0 < Ω.radius)
    (a : Contacts Ω P A₁ A₂) (b : Contacts Ω P B₁ B₂) (c : Contacts Ω P C₁ C₂) :
    ∃ X ∈ line[ℝ, Ω.center, P],
      X ∈ line[ℝ, A₁, A₂] ∧ X ∈ line[ℝ, B₁, B₂] ∧ X ∈ line[ℝ, C₁, C₂] := by
  refine ⟨Q Ω P, ?_, chord hr a, chord hr b, chord hr c⟩
  apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
  exact ⟨(weight Ω P)⁻¹, by rw [AffineMap.lineMap_apply_module, Q]; module⟩

end Bariz.Turkey.MO2023.P2
