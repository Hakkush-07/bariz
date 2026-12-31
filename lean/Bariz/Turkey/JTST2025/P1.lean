module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Side
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.Geometry.Euclidean.Sphere.Basic

import Mathlib.Geometry.Euclidean.Similarity
import Mathlib.Geometry.Euclidean.Sphere.Power
import Mathlib.Tactic.Linarith

/-!
# Turkey JBMO Team Selection Test 2025, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3566372p34801445) ·
[Author's solution](https://hakan-karakus.com/problems#2025-turkiye-jbmo-tst-p1)

## Restatement

Let $ABCD$ be a cyclic quadrilateral and let $E$ be the intersection of the
lines $AB$ and $CD$. Points $K$ and $L$ lie on the sides $CD$ and $AB$,
respectively, and satisfy
$$
\angle KAD=\angle KBC,\qquad \angle LDA=\angle LCB.
$$
Prove that $EK=EL$.

## Solution

Since $AB$ and $CD$ are opposite sides, $A,B$ lie on one ray from $E$ and
$C,D$ on another. By the power of $E$,
$$
EA\cdot EB=EC\cdot ED.
$$
Thus $EA/EC=ED/EB$. The included angles at $E$ agree, so
$\triangle AED\sim\triangle CEB$ and $\angle EDA=\angle EBC$.

![The two secants of ABCD through E](../../../../static/figures/jtst2025-p1.png)

Now consider the first angle condition. If $C$ is nearer to $E$ than $D$,
the order is $E,C,K,D$, allowing $K$ to coincide with either endpoint. Then
$$
\angle EAD=\angle EAK+\angle KAD,\qquad
\angle EBK=\angle EBC+\angle KBC.
$$
If $D$ is nearer, the two additions become subtractions. Either way,
$\angle KAD=\angle KBC$ gives
$$
\angle EAK+\angle EBK=\angle EAD+\angle EBC
=\angle EAD+\angle EDA.
$$
Triangles $AEK$ and $AED$ have the same angle at $E$. Comparing their angle
sums now gives $\angle AKE=\angle KBE$. Hence $\triangle AKE\sim\triangle KBE$
and $EK^2=EA\cdot EB$.

Exchanging the two sides gives $EL^2=EC\cdot ED$ by the second angle condition.
The two products are equal, so $EK=EL$. $\square$
-/

open EuclideanGeometry
open scoped Affine EuclideanSpace

namespace Bariz.Turkey.JTST2025.P1

public abbrev Point := EuclideanSpace ℝ (Fin 2)

variable {A B C D E K L : Point}

/-- The intersection of the sidelines lies outside each side, so its two
endpoints lie on the same ray from $E$. Either endpoint may be nearer. -/
lemma secant_order {s : AffineSubspace ℝ Point} (side : s.SSameSide A B)
    (he : E ∈ s) (hab : E ∈ line[ℝ, A, B]) : Wbtw ℝ E A B ∨ Wbtw ℝ E B A := by
  rcases (collinear_insert_of_mem_affineSpan_pair hab).wbtw_or_wbtw_or_wbtw with h | h | h
  · exact Or.inl h
  · exact Or.inr h.symm
  · exact (side.not_wOppSide (h.symm.wOppSide₁₃ he)).elim

lemma same_angle (order : Wbtw ℝ E A B ∨ Wbtw ℝ E B A) (ha : A ≠ E) (hb : B ≠ E)
    (X : Point) : ∠ A E X = ∠ B E X := by
  rcases order with h | h
  · exact h.angle_eq_left X ha
  · exact (h.angle_eq_left X hb).symm

lemma off_line {s : AffineSubspace ℝ Point} (ha : A ∉ s) (hb : B ∈ s) (hc : C ∈ s)
    (hne : B ≠ C) : ¬ Collinear ℝ ({A, B, C} : Set Point) := by
  intro col
  apply ha
  exact affineSpan_pair_le_of_mem_of_mem hb hc
    (col.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hne)

/-- The equal angles cancel in either order along the secant. -/
lemma split_angles (cd : (line[ℝ, C, D]).SSameSide A B) (he : E ∈ line[ℝ, C, D])
    (order : Wbtw ℝ E C D ∨ Wbtw ℝ E D C) (hk : Wbtw ℝ C K D)
    (eq : ∠ K A D = ∠ K B C) :
    ∠ E A K + ∠ E B K = ∠ E A D + ∠ E B C := by
  have neA {X} (h : X ∈ line[ℝ, C, D]) : A ≠ X :=
    (ne_of_mem_of_not_mem h cd.left_notMem).symm
  have neB {X} (h : X ∈ line[ℝ, C, D]) : B ≠ X :=
    (ne_of_mem_of_not_mem h cd.right_notMem).symm
  rcases order with h | h
  · -- The order is E, C, K, D.
    have atA := angle_add_of_ne_of_ne (neA he) (neA (right_mem_affineSpan_pair ℝ C D))
      (h.trans_right hk)
    have atB := angle_add_of_ne_of_ne (neB he) (neB hk.mem_affineSpan) (h.trans_right_left hk)
    rw [angle_comm C B K] at atB
    linarith only [atA, atB, eq]
  · -- The order is E, D, K, C.
    have atA := angle_add_of_ne_of_ne (neA he) (neA hk.mem_affineSpan) (h.trans_right_left hk.symm)
    have atB := angle_add_of_ne_of_ne (neB he) (neB (left_mem_affineSpan_pair ℝ C D))
      (h.trans_right hk.symm)
    rw [angle_comm D A K] at atA
    linarith only [atA, atB, eq]

/-- Power of a point gives the side ratios for $AED$ and $CEB$.
The two angles at $D$ and $B$ therefore agree. -/
lemma angle_from_power (t₁ : ¬ Collinear ℝ ({A, E, D} : Set Point))
    (t₂ : ¬ Collinear ℝ ({C, E, B} : Set Point)) (vertex : ∠ A E D = ∠ C E B)
    (power : dist A E * dist B E = dist C E * dist D E) : ∠ E D A = ∠ E B C := by
  rw [dist_comm B E, dist_comm D E, mul_comm (dist C E)] at power
  exact (similar_of_side_angle_side t₁ t₂ vertex power).angle_eq_all.2.1

/-- Equal angles give $AKE \sim KBE$, hence $EA/EK = EK/EB$. -/
lemma square_from_angles (t : ¬ Collinear ℝ ({A, K, E} : Set Point))
    (atK : ∠ A K E = ∠ K B E) (atE : ∠ K E A = ∠ B E K) :
    dist E K ^ 2 = dist A E * dist B E := by
  obtain ⟨r, _, scale⟩ := (similar_of_angle_angle t atK atE).exists_pos_dist_eq
  have ea : dist A E = r * dist K E := scale 0 2
  have ek : dist K E = r * dist B E := scale 1 2
  rw [dist_comm E K, sq, ea, mul_right_comm r, ← ek]

/-- The first angle condition forces $EK$ to be the geometric mean of $EA$ and $EB$. -/
lemma distance_sq (ab : (line[ℝ, A, B]).SSameSide C D) (cd : (line[ℝ, C, D]).SSameSide A B)
    (eab : E ∈ line[ℝ, A, B]) (ecd : E ∈ line[ℝ, C, D])
    (power : dist A E * dist B E = dist C E * dist D E)
    (hk : Wbtw ℝ C K D) (eq : ∠ K A D = ∠ K B C) :
    dist E K ^ 2 = dist A E * dist B E := by
  have ha := (ne_of_mem_of_not_mem ecd cd.left_notMem).symm
  have hb := (ne_of_mem_of_not_mem ecd cd.right_notMem).symm
  have hc := (ne_of_mem_of_not_mem eab ab.left_notMem).symm
  have hd := (ne_of_mem_of_not_mem eab ab.right_notMem).symm
  have hke : K ≠ E := fun h => ab.not_wOppSide (hk.wOppSide₁₃ (h.symm ▸ eab))
  have order := secant_order ab eab ecd
  have ray := same_angle (secant_order cd ecd eab) ha hb
  have vertex : ∠ A E D = ∠ C E B := by
    rw [ray, angle_comm B E D, same_angle order hc hd]
  have atD := angle_from_power
    (off_line cd.left_notMem ecd (right_mem_affineSpan_pair ℝ C D) hd.symm)
    (off_line ab.left_notMem eab (right_mem_affineSpan_pair ℝ A B) hb.symm) vertex power
  -- The ray EK is also the ray ED, even if K is an endpoint.
  have along : ∠ K E A = ∠ D E A := by
    rcases order with h | h
    · exact (h.trans_right hk).angle_eq_left A hke
    · exact ((h.trans_right_left hk.symm).angle_eq_left A hd).symm
  have atK : ∠ A K E = ∠ K B E := by
    have sumAD := angle_add_angle_add_angle_eq_pi D ha
    have sumAK := angle_add_angle_add_angle_eq_pi K ha
    have split := split_angles cd ecd order hk eq
    rw [angle_comm A D E] at sumAD
    linarith only [sumAD, sumAK, split, atD, along, angle_comm K B E]
  exact square_from_angles (off_line cd.left_notMem hk.mem_affineSpan ecd hke)
    atK ((angle_comm K E A).trans (ray K))

/-- The hypotheses `ab` and `cd` record that $AB$ and $CD$ are sides of the
quadrilateral. Each line has the other two vertices strictly on the same side.
The two `Wbtw` hypotheses allow the endpoints of the closed segments. -/
public theorem solution (circle : Concyclic ({A, B, C, D} : Set Point))
    (ab : (line[ℝ, A, B]).SSameSide C D) (cd : (line[ℝ, C, D]).SSameSide A B)
    (eab : E ∈ line[ℝ, A, B]) (ecd : E ∈ line[ℝ, C, D])
    (hk : Wbtw ℝ C K D) (hl : Wbtw ℝ A L B)
    (h₁ : ∠ K A D = ∠ K B C) (h₂ : ∠ L D A = ∠ L C B) :
    dist E K = dist E L := by
  have power := mul_dist_eq_mul_dist_of_cospherical circle.1 eab ecd
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  calc
    dist E K ^ 2 = dist A E * dist B E := distance_sq ab cd eab ecd power hk h₁
    _ = dist C E * dist D E := power
    _ = dist E L ^ 2 := (distance_sq cd ab ecd eab power.symm hl h₂.symm).symm

end Bariz.Turkey.JTST2025.P1
