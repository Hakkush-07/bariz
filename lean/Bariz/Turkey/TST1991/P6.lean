module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 1991, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h396482p2204798)

## Restatement

Let $U$ be the sum of the six edge lengths of a tetrahedron $OABC$,
and let $V$ be the volume of the convex hull of its six edge midpoints.
Prove that
$$
V\le\frac{(U-OA-BC)(U-OB-AC)(U-OC-AB)}{2^7\cdot 3}.
$$

## Solution

Denote the midpoints of the pairs $(OA,BC),(OB,AC),(OC,AB)$ by
$(X,X'),(Y,Y'),(Z,Z')$, respectively. The segments $XX',YY',ZZ'$
all have the centroid as midpoint. Write $u=X'-X$, $v=Y'-Y$,
$w=Z'-Z$ for the three diagonals of the midpoint octahedron.

Cut the octahedron into four tetrahedra along $XX'$, taking the
other two vertices from the pairs $(Y,Y')$ and $(Z,Z')$. In $XX'YZ$
the three edge vectors at $X$ are $u,(u-v)/2,(u-w)/2$. Thus its
volume is $|\det(u,v,w)|/24$. The other three choices change only
the signs of $v,w$ in this calculation. Consequently
$$
6V=|\det(u,v,w)|\le |u|\,|v|\,|w|.
$$
Now $2u=\overrightarrow{OB}+\overrightarrow{AC}
=\overrightarrow{OC}+\overrightarrow{AB}$. Adding the two triangle
inequalities gives $4|u|\le OB+AC+OC+AB=U-OA-BC$.
Multiplying this and its two cyclic analogues proves the result
since $6\cdot4^3=2^7\cdot3$. $\square$

## Formalization

The vertices are arbitrary real triples. The volume of the octahedron
is computed by the four-tetrahedron dissection above, using the scalar
triple product for each tetrahedron.
-/

namespace Bariz.Turkey.TST1991.P6

public abbrev Vec := ℝ × ℝ × ℝ

@[expose] public def dot (x y : Vec) : ℝ :=
  x.1 * y.1 + x.2.1 * y.2.1 + x.2.2 * y.2.2

@[expose] public def cross (x y : Vec) : Vec :=
  (x.2.1 * y.2.2 - x.2.2 * y.2.1, x.2.2 * y.1 - x.1 * y.2.2, x.1 * y.2.1 - x.2.1 * y.1)

@[expose] public noncomputable def length (x : Vec) : ℝ := Real.sqrt (dot x x)

@[expose] public noncomputable def mid (x y : Vec) : Vec :=
  ((x.1 + y.1) / 2, (x.2.1 + y.2.1) / 2, (x.2.2 + y.2.2) / 2)

@[expose] public noncomputable def tetra (A B C D : Vec) : ℝ :=
  |dot (B - A) (cross (C - A) (D - A))| / 6

@[expose] public noncomputable def volume (X X' Y Y' Z Z' : Vec) : ℝ :=
  tetra X X' Y Z + tetra X X' Y' Z + tetra X X' Y' Z' + tetra X X' Y Z'

@[expose] public noncomputable def edgeSum (O A B C : Vec) : ℝ :=
  length (A - O) + length (B - O) + length (C - O) +
    length (C - B) + length (C - A) + length (B - A)

private lemma len_nonneg (x : Vec) : 0 ≤ length x := Real.sqrt_nonneg _

private lemma len_sq (x : Vec) : length x ^ 2 = dot x x := by
  apply Real.sq_sqrt
  simp only [dot, ← sq]
  positivity

private lemma bounds (x y : Vec) :
    |dot x y| ≤ length x * length y ∧ length (cross x y) ≤ length x * length y := by
  have lagrange : dot x y ^ 2 + length (cross x y) ^ 2 = (length x * length y) ^ 2 := by
    rw [mul_pow, len_sq, len_sq, len_sq]
    dsimp [dot, cross]
    ring
  have nn := mul_nonneg (len_nonneg x) (len_nonneg y)
  constructor
  · apply le_of_sq_le_sq _ nn
    rw [sq_abs, ← lagrange]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · apply le_of_sq_le_sq _ nn
    rw [← lagrange]
    exact le_add_of_nonneg_left (sq_nonneg _)

private lemma triangle (x y : Vec) : length (x + y) ≤ length x + length y := by
  have expand : dot (x + y) (x + y) = dot x x + 2 * dot x y + dot y y := by
    dsimp [dot]
    ring
  apply le_of_sq_le_sq _ (add_nonneg (len_nonneg _) (len_nonneg _))
  rw [add_sq, len_sq, len_sq, len_sq, expand]
  linarith only [(le_abs_self _).trans (bounds x y).1]

private lemma twice (x : Vec) : length (x + x) = 2 * length x := by
  apply (sq_eq_sq₀ (len_nonneg _) (mul_nonneg (by norm_num) (len_nonneg _))).mp
  rw [mul_pow, len_sq, len_sq]
  dsimp [dot]
  ring

private lemma reverse (x y : Vec) : length (x - y) = length (y - x) := by
  apply (sq_eq_sq₀ (len_nonneg _) (len_nonneg _)).mp
  rw [len_sq, len_sq]
  dsimp [dot]
  ring

private lemma diagonal (O A B C : Vec) :
    4 * length (mid B C - mid O A) ≤
      length (B - O) + length (C - O) + length (C - A) + length (B - A) := by
  let u := mid B C - mid O A
  have a := triangle (B - O) (C - A)
  have b := triangle (C - O) (B - A)
  have f : B - O + (C - A) = u + u := by ext <;> dsimp [u, mid] <;> ring
  have g : C - O + (B - A) = u + u := by ext <;> dsimp [u, mid] <;> ring
  rw [f, twice] at a
  rw [g, twice] at b
  linarith only [a, b]

private lemma piece {X X' Y Y' Z Z' : Vec} (hy : X + X' = Y + Y') (hz : X + X' = Z + Z') :
    tetra X X' Y Z = |dot (X' - X) (cross (Y' - Y) (Z' - Z))| / 24 := by
  have diff {P P' : Vec} (e : X + X' = P + P') :
      P' - P = (X' - X) - (P - X) - (P - X) := by
    have ep : P' = X + X' - P := eq_sub_iff_add_eq.mpr ((add_comm _ _).trans e.symm)
    rw [ep]
    ext <;> dsimp <;> ring
  have det (u v w : Vec) :
      dot u (cross (u - v - v) (u - w - w)) = 4 * dot u (cross v w) := by
    dsimp [dot, cross]
    ring
  rw [tetra, diff hy, diff hz, det, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  ring

private lemma volume_eq {X X' Y Y' Z Z' : Vec} (hy : X + X' = Y + Y') (hz : X + X' = Z + Z') :
    volume X X' Y Y' Z Z' = |dot (X' - X) (cross (Y' - Y) (Z' - Z))| / 6 := by
  have hy' := hy.trans (add_comm Y Y')
  have hz' := hz.trans (add_comm Z Z')
  have left (x y z : Vec) : dot x (cross (-y) z) = -dot x (cross y z) := by
    dsimp [dot, cross]
    ring
  have right (x y z : Vec) : dot x (cross y (-z)) = -dot x (cross y z) := by
    dsimp [dot, cross]
    ring
  rw [volume, piece hy hz, piece hy' hz, piece hy' hz', piece hy hz',
    ← neg_sub Y' Y, ← neg_sub Z' Z]
  simp only [left, right, abs_neg]
  ring

public theorem solution (O A B C : Vec) :
    let U := edgeSum O A B C
    volume (mid O A) (mid B C) (mid O B) (mid A C) (mid O C) (mid A B) ≤
      (U - length (A - O) - length (C - B)) * (U - length (B - O) - length (C - A)) *
        (U - length (C - O) - length (B - A)) / (2 ^ 7 * 3) := by
  intro U
  have hy : mid O A + mid B C = mid O B + mid A C := by ext <;> dsimp [mid] <;> ring
  have hz : mid O A + mid B C = mid O C + mid A B := by ext <;> dsimp [mid] <;> ring
  rw [volume_eq hy hz]
  let u := mid B C - mid O A
  let v := mid A C - mid O B
  let w := mid A B - mid O C
  have ha : 4 * length u ≤ U - length (A - O) - length (C - B) := by
    unfold U edgeSum u
    linarith only [diagonal O A B C]
  have hb : 4 * length v ≤ U - length (B - O) - length (C - A) := by
    have h := diagonal O B A C
    rw [reverse A B] at h
    unfold U edgeSum v
    linarith only [h]
  have hc : 4 * length w ≤ U - length (C - O) - length (B - A) := by
    have h := diagonal O C A B
    rw [reverse A C, reverse B C] at h
    unfold U edgeSum w
    linarith only [h]
  have triple := (bounds u (cross v w)).1.trans
    (mul_le_mul_of_nonneg_left (bounds v w).2 (len_nonneg u))
  have nn (x : Vec) : 0 ≤ 4 * length x := mul_nonneg (by norm_num) (len_nonneg _)
  have prod := mul_le_mul ha (mul_le_mul hb hc (nn w) ((nn v).trans hb))
    (mul_nonneg (nn v) (nn w)) ((nn u).trans ha)
  linarith only [triple, prod]

end Bariz.Turkey.TST1991.P6
