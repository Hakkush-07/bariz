module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2024, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3279871p30201264)

## Restatement

Let $H$ and $G$ be the orthocenter and centroid of a scalene triangle $ABC$.
Choose points $A_b,A_c$ on the lines $AB,AC$, respectively, such that
$B,C,A_b,A_c$ are concyclic and $A_b,H,A_c$ are collinear. Let $O_a$ be the
circumcenter of $AA_bA_c$. Define $O_b,O_c$ cyclically. Prove that the
centroid of $O_aO_bO_c$ lies on $HG$.

## Solution

We show that the new centroid is the midpoint of $HG$.

Take $A$ as origin and write $b,c,h,o$ for the position vectors of $B,C,H,O_a$.
Set $t=b\cdot c$. The altitudes give $h\cdot b=h\cdot c=t$.
Write $A_b=ub$ and $A_c=vc$, using directed ratios. By the power of $A$,
$$
u|b|^2=v|c|^2=w.
$$
As $H$ is on $A_bA_c$, we have $h=sb+rc$ with $s/u+r/v=1$. Hence
$$
w=s|b|^2+r|c|^2=(t-rt)+(t-st)=2t-|h|^2.
$$
On the other hand, $2o\cdot b=u|b|^2=w$ and similarly $2o\cdot c=w$.

Let $Z_a=2o-h$. This is the vector from $H$ to the antipode of $A$ in
$(AA_bA_c)$. We have
$$
Z_a\cdot\overrightarrow{AB}=Z_a\cdot\overrightarrow{AC}
=t-|h|^2=-\overrightarrow{HA}\cdot\overrightarrow{HB}.
$$
The last scalar is unchanged by cycling the vertices, since $AH\perp BC$ and
similarly at $B,C$. Thus the projections of $Z_a,Z_b$ onto $AB$ cancel, while
$Z_c$ is perpendicular to $AB$. Their sum is also perpendicular to $AC$, so
$Z_a+Z_b+Z_c=0$. This gives $2(O_a+O_b+O_c)=A+B+C+3H$, as desired. $\square$
-/

open scoped Affine RealInnerProductSpace

namespace Bariz.Turkey.TST2024.P5

public abbrev Point := EuclideanSpace ℝ (Fin 2)

/-- U and V are the second intersections of AB and AC with the circle through
B and C. The parameters u and v are directed ratios, so extensions are allowed. -/
public structure Construction (A B C H O : Point) where
  U : Point
  V : Point
  M : Point
  u : ℝ
  v : ℝ
  alongB : U - A = u • (B - A)
  alongC : V - A = v • (C - A)
  ub : u ≠ 1
  vc : v ≠ 1
  ua : u ≠ 0
  va : v ≠ 0
  circleB : dist B M = dist U M
  circleC : dist C M = dist V M
  circleBC : dist B M = dist C M
  lineUV : H ∈ line[ℝ, U, V]
  radiusU : dist U O = dist A O
  radiusV : dist V O = dist A O

variable {A B C H O U M : Point} {u : ℝ}

lemma distance_formula (A B M : Point) :
    dist B M ^ 2 = ⟪B - A, B - A⟫ - 2 * ⟪M - A, B - A⟫ + ⟪M - A, M - A⟫ := by
  rw [dist_eq_norm, ← sub_sub_sub_cancel_right B M A, ← real_inner_self_eq_norm_sq,
    inner_sub_left, inner_sub_right _ (B - A) (M - A), inner_sub_right _ (B - A) (M - A),
    real_inner_comm (B - A) (M - A)]
  ring

lemma secant (along : U - A = u • (B - A)) (ne : u ≠ 1) (eq : dist B M = dist U M) :
    dist B M ^ 2 = ⟪M - A, M - A⟫ - u * ⟪B - A, B - A⟫ := by
  have h := congrArg (fun x : ℝ => x ^ 2) eq
  rw [distance_formula A B, distance_formula A U, along, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_right] at h
  rw [distance_formula A B]
  apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
  linear_combination -h

lemma radius (along : U - A = u • (B - A)) (ne : u ≠ 0) (eq : dist U O = dist A O) :
    2 * ⟪O - A, B - A⟫ = u * ⟪B - A, B - A⟫ := by
  have h := congrArg (fun x : ℝ => x ^ 2) eq
  rw [distance_formula A U, distance_formula A A, along, sub_self, inner_zero_left,
    inner_zero_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right] at h
  apply mul_left_cancel₀ ne
  linear_combination -h

lemma projection (f : Construction A B C H O)
    (hb : ⟪H - B, C - A⟫ = 0) (hc : ⟪H - C, B - A⟫ = 0) :
    ⟪(2 : ℝ) • O - A - H, B - A⟫ = -⟪H - A, H - B⟫ ∧
    ⟪(2 : ℝ) • O - A - H, C - A⟫ = -⟪H - A, H - B⟫ := by
  have power : f.u * ⟪B - A, B - A⟫ = f.v * ⟪C - A, C - A⟫ := by
    have e := secant f.alongB f.ub f.circleB
    rw [f.circleBC, secant f.alongC f.vc f.circleC] at e
    linarith
  have ob := radius f.alongB f.ua f.radiusU
  have oc := radius f.alongC f.va f.radiusV
  obtain ⟨k, hk⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp f.lineUV
  rw [AffineMap.lineMap_apply_module] at hk
  have h : H - A = ((1 - k) * f.u) • (B - A) + (k * f.v) • (C - A) := by
    rw [mul_smul, mul_smul, ← f.alongB, ← f.alongC]
    calc
      _ = ((1 - k) • f.U + k • f.V) - A := by rw [hk]
      _ = _ := by module
  rw [← sub_sub_sub_cancel_right H B A, inner_sub_left] at hb
  rw [← sub_sub_sub_cancel_right H C A, inner_sub_left, real_inner_comm (B - A) (C - A)] at hc
  have formula : f.u * ⟪B - A, B - A⟫ =
      2 * ⟪B - A, C - A⟫ - ⟪H - A, H - A⟫ := by
    have b := congrArg (fun X => ⟪X, B - A⟫) h
    have c := congrArg (fun X => ⟪X, C - A⟫) h
    have d := congrArg (fun X => ⟪X, H - A⟫) h
    simp only [inner_add_left, real_inner_smul_left] at b c d
    rw [real_inner_comm (B - A) (C - A)] at b
    rw [real_inner_comm (H - A) (B - A), real_inner_comm (H - A) (C - A)] at d
    linear_combination -b - c + d + (1 + (1 - k) * f.u) * hc + (1 + k * f.v) * hb +
      k * power
  rw [show (2 : ℝ) • O - A - H = (2 : ℝ) • (O - A) - (H - A) by module,
    ← sub_sub_sub_cancel_right H B A, inner_sub_right _ (H - A) (B - A), inner_sub_left,
    inner_sub_left ((2 : ℝ) • (O - A)) (H - A) (C - A),
    real_inner_smul_left, real_inner_smul_left]
  constructor <;> linarith

@[expose] public noncomputable def centroid (A B C : Point) : Point :=
  (1 / 3 : ℝ) • (A + B + C)

/-- The altitudes through A, B, C are expressed by their perpendicularities. -/
public theorem solution {Oa Ob Oc : Point}
    (triangle : LinearIndependent ℝ ![B - A, C - A])
    (ha : ⟪H - A, C - B⟫ = 0) (hb : ⟪H - B, A - C⟫ = 0) (hc : ⟪H - C, B - A⟫ = 0)
    (fa : Construction A B C H Oa) (fb : Construction B C A H Ob)
    (fc : Construction C A B H Oc) :
    centroid Oa Ob Oc ∈ line[ℝ, H, centroid A B C] := by
  have za := projection fa (by rw [← neg_sub A C, inner_neg_right, hb, neg_zero]) hc
  have zb := projection fb (by rw [← neg_sub B A, inner_neg_right, hc, neg_zero]) ha
  have zc := projection fc (by rw [← neg_sub C B, inner_neg_right, ha, neg_zero]) hb
  let Z := (2 : ℝ) • Oa - A - H + ((2 : ℝ) • Ob - B - H) + ((2 : ℝ) • Oc - C - H)
  have ab : ⟪H - A, H - B⟫ = ⟪H - B, H - C⟫ := by
    rw [real_inner_comm, ← sub_eq_zero, ← inner_sub_right, sub_sub_sub_cancel_left]
    rw [← neg_sub A C, inner_neg_right, hb, neg_zero]
  have bc : ⟪H - B, H - C⟫ = ⟪H - C, H - A⟫ := by
    rw [real_inner_comm, ← sub_eq_zero, ← inner_sub_right, sub_sub_sub_cancel_left]
    rw [← neg_sub B A, inner_neg_right, hc, neg_zero]
  have alongB : ⟪Z, B - A⟫ = 0 := by
    unfold Z
    rw [inner_add_left, inner_add_left, za.1, ← neg_sub A B, inner_neg_right, zb.2,
      neg_sub, ← sub_sub_sub_cancel_right B A C, inner_sub_right _ (B - C) (A - C),
      zc.2, zc.1, ab]
    ring
  have alongC : ⟪Z, C - A⟫ = 0 := by
    unfold Z
    rw [inner_add_left, inner_add_left, za.2, ← neg_sub A C, inner_neg_right,
      ← sub_sub_sub_cancel_right A C B, inner_sub_right _ (A - B) (C - B), zb.2, zb.1,
      sub_sub_sub_cancel_right, inner_neg_right, zc.1, ab, bc]
    ring
  have zero : Z = 0 := by
    have span := triangle.span_eq_top_of_card_eq_finrank (by simp [Point])
    rw [Matrix.range_cons_cons_empty] at span
    obtain ⟨x, y, eq⟩ := Submodule.mem_span_pair.mp
      (show Z ∈ Submodule.span ℝ {B - A, C - A} by rw [span]; exact Submodule.mem_top)
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    calc
      _ = ⟪Z, x • (B - A) + y • (C - A)⟫ := by rw [eq]
      _ = 0 := by rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
                        alongB, alongC, mul_zero, mul_zero, add_zero]
  refine mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨1 / 2, ?_⟩
  rw [AffineMap.lineMap_apply_module]
  unfold centroid
  calc
    _ = (1 / 3 : ℝ) • (Oa + Ob + Oc) - (1 / 6 : ℝ) • Z := by unfold Z; module
    _ = _ := by rw [zero, smul_zero, sub_zero]

end Bariz.Turkey.TST2024.P5
