module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 1990, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h553550p3215947)

## Restatement

In a convex quadrilateral $ABCD$, trisect the directed sides
$AB,BC,CD,DA$ at $(E,F),(G,H),(K,L),(M,N)$, in that order.
Let $P=NG\cap LE$, $Q=NG\cap KF$, $R=MH\cap KF$ and $S=MH\cap LE$.
Prove that $[ABCD]=9[PQRS]$ and $NP=PQ=QG$.

## Solution

Write $T(X,Y)=(2X+Y)/3$ for the first trisection point of $XY$.
Taking the first trisection point twice gives
$$
T(N,G)=\frac{4A+2D+2B+C}{9}=T(E,L).
$$
This common point is $P$. By the same calculation with the vertices
permuted, $Q=T(G,N)$, $R=T(H,M)$ and $S=T(M,H)$. In particular,
$P,Q$ trisect $NG$. Subtracting the expressions for opposite points gives
$$
\overrightarrow{PR}=\tfrac13\overrightarrow{AC},\qquad
\overrightarrow{QS}=\tfrac13\overrightarrow{BD}.
$$
The area of a quadrilateral is half the absolute determinant of its
diagonals, so the area ratio is $9$. $\square$

## Formalization

The four intersections are specified as singleton intersections of
segments. The second conclusion gives equality of the directed vectors,
which implies equality of their lengths.
-/

namespace Bariz.Turkey.TST1990.P4

public abbrev Point := ℝ × ℝ

@[expose] public noncomputable def third (A B : Point) : Point :=
  ((2 * A.1 + B.1) / 3, (2 * A.2 + B.2) / 3)

@[expose] public def OnSegment (A B X : Point) : Prop :=
  ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
    X = ((1 - t) * A.1 + t * B.1, (1 - t) * A.2 + t * B.2)

@[expose] public def Crossing (A B C D X : Point) : Prop :=
  ∀ Y, OnSegment A B Y ∧ OnSegment C D Y ↔ Y = X

@[expose] public noncomputable def area (A B C D : Point) : ℝ :=
  |(C.1 - A.1) * (D.2 - B.2) - (C.2 - A.2) * (D.1 - B.1)| / 2

private lemma onThird (A B : Point) : OnSegment A B (third A B) := by
  refine ⟨1 / 3, by norm_num, by norm_num, ?_⟩
  ext <;> dsimp [third] <;> ring

private lemma locate {A B C D P : Point}
    (h : Crossing (third A D) (third B C) (third A B) (third D C) P) :
    P = third (third A D) (third B C) := by
  have swap : third (third A D) (third B C) = third (third A B) (third D C) := by
    ext <;> dsimp [third] <;> ring
  exact ((h _).mp ⟨onThird _ _, by rw [swap]; exact onThird _ _⟩).symm

public theorem solution (A B C D P Q R S : Point)
    (hp : Crossing (third A D) (third B C) (third A B) (third D C) P)
    (hq : Crossing (third B C) (third A D) (third B A) (third C D) Q)
    (hr : Crossing (third C B) (third D A) (third C D) (third B A) R)
    (hs : Crossing (third D A) (third C B) (third D C) (third A B) S) :
    area A B C D = 9 * area P Q R S ∧ P - third A D = Q - P ∧ Q - P = third B C - Q := by
  rw [locate hp, locate hq, locate hr, locate hs]
  refine ⟨?_, ?_, ?_⟩
  · dsimp [area, third]
    rw [← mul_div_assoc, ← abs_of_pos (by norm_num : (0 : ℝ) < 9), ← abs_mul]
    congr 2
    ring
  · ext <;> dsimp [third] <;> ring
  · ext <;> dsimp [third] <;> ring

end Bariz.Turkey.TST1990.P4
