module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Sphere

import Mathlib.Geometry.Euclidean.Triangle

/-!
# Turkey Junior Mathematical Olympiad 2024, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3466025p33505420)

## Restatement

Let $P,Q$ be distinct interior points of triangle $ABC$ satisfying
$\angle APB = \angle AQC$ and $\angle APC = \angle AQB$.
The circumcircle of $APQ$ meets the lines $AB$ and $AC$ again at $K$ and $L$,
respectively. Prove that $B,C,L,K$ are concyclic.

## Solution

Use directed angles modulo $180^\circ$. Since $P$ and $Q$ are interior, $P$ lies
on the same side of $AB$ as $C$, and $Q$ lies on the same side of $AC$ as $B$.
Thus $\angle BPA$ and $\angle AQC$ have the same orientation. Applying the same
reasoning with $P$ and $Q$ exchanged gives
$$
\angle BPA = \angle AQC, \qquad \angle BQA = \angle APC.
$$
Adding gives $\angle BPC = \angle BQC$, so $B,C,P,Q$ lie on a circle.
In particular, chord $CP$ gives $\angle CQP = \angle CBP$.

On the circle through $A,P,Q$, use the chords $AL$ and $PL$. Since $A,L,C$
are collinear, $\angle PQL = \angle PAL = \angle PAC$. Hence
$$
\begin{aligned}
\angle AKL &= \angle AQL \\
&= \angle AQP + \angle PQL \\
&= \angle CQP + \angle AQC + \angle PAC \\
&= \angle CBP + \angle BPA + \angle PAC \\
&= \angle BCA.
\end{aligned}
$$
The last sum measures the turn from $CB$ to $AC$ via $BP$ and $PA$.
Since $A,B,K$ and $A,C,L$ are collinear, we get $\angle BKL = \angle BCL$,
which proves the claim. If $K=B$ or $L=C$, the remaining distinct points
already lie on a circle. $\square$
-/

open EuclideanGeometry
open scoped Affine EuclideanSpace Module.Oriented.Arbitrary

namespace Bariz.Turkey.JMO2024.P2

public abbrev Point := EuclideanSpace ℝ (Fin 2)

/-- An interior point lies strictly on the same side of each sideline as the opposite vertex. -/
public structure Inside (A B C X : Point) : Prop where
  ab : (line[ℝ, A, B]).SSameSide C X
  ac : (line[ℝ, A, C]).SSameSide B X
  bc : (line[ℝ, B, C]).SSameSide A X

variable {A B C P Q K L : Point}

-- Doubling a directed angle in ℝ / 2πℤ lets us compare angles modulo π.
local notation "∡₂" a:max b:max c:max => (2 : ℤ) • (∡ a b c)

lemma Inside.ne_a (h : Inside A B C P) : P ≠ A :=
  (ne_of_mem_of_not_mem (left_mem_affineSpan_pair ℝ A B) h.ab.right_notMem).symm

lemma Inside.ne_b (h : Inside A B C P) : P ≠ B :=
  (ne_of_mem_of_not_mem (right_mem_affineSpan_pair ℝ A B) h.ab.right_notMem).symm

lemma Inside.ne_c (h : Inside A B C P) : P ≠ C :=
  (ne_of_mem_of_not_mem (right_mem_affineSpan_pair ℝ A C) h.ac.right_notMem).symm

/-- The interior conditions determine the signs when we pass to directed angles. -/
lemma directed_angle (hP : Inside A B C P) (hQ : Inside A B C Q)
    (h : ∠ A P B = ∠ A Q C) : ∡ B P A = ∡ A Q C := by
  apply oangle_eq_of_angle_eq_of_sign_eq ((angle_comm B P A).trans h)
  calc
    (∡ B P A).sign = (∡ B C A).sign :=
      hP.ab.oangle_sign_eq (right_mem_affineSpan_pair ℝ A B) (left_mem_affineSpan_pair ℝ A B)
    _ = (∡ A B C).sign := oangle_rotate_sign A B C
    _ = (∡ A Q C).sign :=
      (hQ.ac.oangle_sign_eq (left_mem_affineSpan_pair ℝ A C) (right_mem_affineSpan_pair ℝ A C)).symm

/-- Both $P$ and $Q$ see $BC$ at the same directed angle. Then use the chord $CP$. -/
lemma chord_cp (hP : Inside A B C P) (hQ : Inside A B C Q) (hPQ : P ≠ Q)
    (h₁ : ∡ B P A = ∡ A Q C) (h₂ : ∡ B Q A = ∡ A P C) :
    ∡₂ C Q P = ∡₂ C B P := by
  have same : ∡ B P C = ∡ B Q C := by
    rw [← oangle_add hP.ne_b.symm hP.ne_a.symm hP.ne_c.symm, h₁, ← h₂,
      oangle_add_swap hQ.ne_b.symm hQ.ne_a.symm hQ.ne_c.symm]
  have hBC : B ≠ C := ne_of_mem_of_not_mem (right_mem_affineSpan_pair ℝ A B) hP.ab.left_notMem
  have noncol : ¬ Collinear ℝ ({B, P, C} : Set Point) := by
    intro col
    exact hP.bc.right_notMem (col.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hBC)
  have cyclic : Cospherical ({B, P, Q, C} : Set Point) :=
    cospherical_of_two_zsmul_oangle_eq_of_not_collinear (by rw [same]) noncol
  rw [show ({B, P, Q, C} : Set Point) = {C, Q, B, P} by ext; simp; tauto] at cyclic
  exact cyclic.two_zsmul_oangle_eq hQ.ne_c hPQ.symm hBC hP.ne_b.symm

/-- The angle sum of a triangle, written modulo π. -/
lemma triangle_turns (hBA : B ≠ A) (hCB : C ≠ B) (hAC : A ≠ C) :
    ∡₂ A B C + ∡₂ B C A = ∡₂ B A C := by
  have h := congrArg (fun θ : Real.Angle => (2 : ℤ) • θ)
    (oangle_add_oangle_add_oangle_eq_pi hBA hCB hAC)
  rw [smul_add, smul_add, oangle_rev B A C, smul_neg, Real.Angle.two_zsmul_coe_pi,
    ← sub_eq_add_neg, sub_eq_zero] at h
  exact h

/-- Follow the lines $CB, BP, PA, AC$. The intermediate turns telescope. -/
lemma sum_of_turns (hP : Inside A B C P) :
    ∡₂ C B P + ∡₂ B P A + ∡₂ P A C = ∡₂ B C A := by
  have hAB : A ≠ B := ne_of_mem_of_not_mem (left_mem_affineSpan_pair ℝ A C) hP.ac.left_notMem
  have hBC : B ≠ C := ne_of_mem_of_not_mem (right_mem_affineSpan_pair ℝ A B) hP.ab.left_notMem
  have hAC : A ≠ C := ne_of_mem_of_not_mem (left_mem_affineSpan_pair ℝ A B) hP.ab.left_notMem
  calc
    _ = ∡₂ C B A + (∡₂ A B P + ∡₂ B P A) + ∡₂ P A C := by
      rw [← oangle_add hBC.symm hAB hP.ne_b, smul_add, add_assoc (∡₂ C B A)]
    _ = ∡₂ C B A + (∡₂ B A P + ∡₂ P A C) := by
      rw [triangle_turns hAB.symm hP.ne_b hP.ne_a.symm, add_assoc]
    _ = ∡₂ C B A + ∡₂ B A C := by
      rw [← smul_add, oangle_add hAB.symm hP.ne_a hAC.symm]
    _ = ∡₂ B C A := triangle_turns hBC hAB hAC.symm

/-- Transfer the angles along chords $AL$ and $PL$ of the circle through $A,P,Q$. -/
lemma angle_at_k (hP : Inside A B C P) (hQ : Inside A B C Q) (hPQ : P ≠ Q)
    (h₁ : ∡ B P A = ∡ A Q C) (h₂ : ∡ B Q A = ∡ A P C)
    (circle : Concyclic ({A, P, Q, K, L} : Set Point))
    (hKA : K ≠ A) (hLA : L ≠ A) (hKL : K ≠ L) (hL : L ∈ line[ℝ, A, C]) :
    ∡₂ A K L = ∡₂ B C A := by
  obtain ⟨s, hs⟩ := cospherical_iff_exists_sphere.mp circle.1
  simp only [Set.insert_subset_iff, Set.singleton_subset_iff, Sphere.mem_coe] at hs
  obtain ⟨hA, hp, hq, hk, hl⟩ := hs
  have hQL : Q ≠ L := (ne_of_mem_of_not_mem hL hQ.ac.right_notMem).symm
  have hCA : C ≠ A := (ne_of_mem_of_not_mem (left_mem_affineSpan_pair ℝ A B)
    hP.ab.left_notMem).symm
  have chordAL := Sphere.two_zsmul_oangle_eq hA hk hq hl hKA hKL hQ.ne_a hQL
  have chordPL := Sphere.two_zsmul_oangle_eq hp hq hA hl hPQ.symm hQL hP.ne_a.symm hLA.symm
  have lineAC := collinear_insert_of_mem_affineSpan_pair hL
  calc
    ∡₂ A K L = ∡₂ A Q L := chordAL
    _ = ∡₂ A Q P + ∡₂ P Q L := by rw [← smul_add, oangle_add hQ.ne_a.symm hPQ hQL.symm]
    _ = ∡₂ A Q P + ∡₂ P A C := by
      rw [chordPL, lineAC.two_zsmul_oangle_eq_right hLA hCA]
    _ = ∡₂ C Q P + ∡₂ A Q C + ∡₂ P A C := by
      rw [← smul_add (2 : ℤ) (∡ C Q P), oangle_add_swap hQ.ne_a.symm hQ.ne_c.symm hPQ]
    _ = ∡₂ C B P + ∡₂ B P A + ∡₂ P A C := by rw [chord_cp hP hQ hPQ h₁ h₂, ← h₁]
    _ = ∡₂ B C A := sum_of_turns hP

lemma off_secant (hB : B ∉ line[ℝ, A, C]) (hL : L ∈ line[ℝ, A, C]) (hCL : C ≠ L) :
    ¬ Collinear ℝ ({B, C, L} : Set Point) := by
  intro col
  have h : B ∈ line[ℝ, L, C] :=
    col.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hCL.symm
  rw [affineSpan_pair_eq_of_left_mem_of_ne hL hCL.symm] at h
  exact hB h

/-- If one of the second intersections is a vertex, only three points remain. -/
lemma circle_through_three (hB : B ∉ line[ℝ, A, C]) (hL : L ∈ line[ℝ, A, C]) :
    Concyclic ({B, C, L} : Set Point) := by
  by_cases hCL : C = L
  · subst L
    simpa using concyclic_pair B C
  have h : Concyclic ({B, C, C, L} : Set Point) :=
    concyclic_of_two_zsmul_oangle_eq_of_not_collinear rfl (off_secant hB hL hCL)
  simpa using h

/-- The circle through the three distinct points $A,P,Q$ meets $AB$ and $AC$ again
at $K$ and $L$. Then $B,C,L,K$ are concyclic. -/
public theorem solution (hP : Inside A B C P) (hQ : Inside A B C Q) (hPQ : P ≠ Q)
    (h₁ : ∠ A P B = ∠ A Q C) (h₂ : ∠ A P C = ∠ A Q B)
    (circle : Concyclic ({A, P, Q, K, L} : Set Point))
    (hK : K ∈ line[ℝ, A, B]) (hKA : K ≠ A) (hL : L ∈ line[ℝ, A, C]) (hLA : L ≠ A) :
    Concyclic ({B, C, L, K} : Set Point) := by
  by_cases hBK : B = K
  · subst K
    exact (circle_through_three hP.ac.left_notMem hL).subset
      (by simp [Set.insert_subset_iff, Set.singleton_subset_iff])
  by_cases hCL : C = L
  · subst L
    exact (circle_through_three hP.ab.left_notMem hK).subset
      (by simp [Set.insert_subset_iff, Set.singleton_subset_iff])
  -- The two sidelines meet only at A.
  have hKL : K ≠ L := by
    intro h
    subst K
    have incl := affineSpan_pair_le_of_right_mem hL
    rw [affineSpan_pair_eq_of_right_mem_of_ne hK hLA] at incl
    exact hP.ac.left_notMem (incl (right_mem_affineSpan_pair ℝ A B))
  have angle := angle_at_k hP hQ hPQ (directed_angle hP hQ h₁)
    (directed_angle hQ hP h₂.symm) circle hKA hLA hKL hL
  -- Replace the lines KA and CA by KB and CL, respectively.
  have ab := collinear_triple_of_mem_affineSpan_pair (right_mem_affineSpan_pair ℝ A B)
    hK (left_mem_affineSpan_pair ℝ A B)
  have ac := collinear_triple_of_mem_affineSpan_pair hL (right_mem_affineSpan_pair ℝ A C)
    (left_mem_affineSpan_pair ℝ A C)
  have hAC : A ≠ C := ne_of_mem_of_not_mem (left_mem_affineSpan_pair ℝ A B) hP.ab.left_notMem
  have same : ∡₂ B C L = ∡₂ B K L := by
    rw [ac.two_zsmul_oangle_eq_right (Ne.symm hCL) hAC,
      ab.two_zsmul_oangle_eq_left hBK hKA.symm, angle]
  rw [Set.pair_comm L K]
  exact concyclic_of_two_zsmul_oangle_eq_of_not_collinear same (off_secant hP.ac.left_notMem hL hCL)

end Bariz.Turkey.JMO2024.P2
