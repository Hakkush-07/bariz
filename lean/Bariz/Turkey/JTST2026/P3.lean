module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Sphere.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Turkey JBMO Team Selection Test 2026, Problem 3

Proposed by Hakan Karakuş.

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3822400p37946490) ·
[Author's solution](https://hakan-karakus.com/problems#2026-turkiye-jbmo-tst-p3)

A hexagon $ABCDEF$ is inscribed in a circle of center $O$, with
$AB=CD=EF$. Its diagonals $AD,BE,CF$ meet at $K$. Let $S$ be the circumcenter
of the triangle formed by the lines $AF,BC,DE$. Prove that $K,O,S$ are collinear.
We prove the author's stronger conclusion that $O$ is the midpoint of $KS$.

## Solution

Let $X=AF\cap BC$, $Y=BC\cap DE$, and $Z=DE\cap AF$, so that $S$ is the circumcenter
of triangle $XYZ$.

![The hexagon and its outer triangle XYZ](../../../../static/figures/jtst2026-p3.png)

Since the equal chords $AB$, $CD$, and $EF$ subtend equal arcs, we have
$$
AD\parallel XY,\qquad BE\parallel XZ,\qquad CF\parallel YZ.
$$
Moreover, $\angle XYZ=\angle XCF=\angle XAB$, so the tangent to $(XYZ)$ at $X$ is
parallel to $AB$. Hence $XS\perp AB$.

Let $U$ and $V$ be the feet of the perpendiculars from $X$ and $K$, respectively, to
$AB$, and let $M$ be the midpoint of $AB$. The quadrilateral $XBKA$ is a
parallelogram, so $M$ is also the midpoint of $XK$. Projecting onto $AB$, we see that
$M$ is the midpoint of $UV$.

Let $O'$ be the midpoint of $SK$. Since $SX$ and $KV$ are both perpendicular to $AB$,
and $M$ is the midpoint of $UV$, we obtain $O'M\perp AB$. Repeating the same argument
cyclically shows that $O'$ lies on the perpendicular bisectors of $AB$, $CD$, and
$EF$. Hence $O'=O$.

Thus $O$ is the midpoint of $SK$. In particular, $K$, $O$, and $S$ are collinear, and
$OK=OS$. $\square$

## Formalization

Let $X=AF\cap BC$, $Y=BC\cap DE$ and $Z=DE\cap AF$. Equal arcs give
$AD\parallel BC$, $BE\parallel FA$, $CF\parallel DE$. Thus $XBKA$ is a
parallelogram, so $X+K=A+B$ in vector notation. Similarly $Y+K=C+D$ and
$Z+K=E+F$.

Reflect $K$ in $O$ to get $T$. By the parallelogram law, with $r$ the radius,
$$
TX^2=\|(A-O)+(B-O)\|^2=4r^2-AB^2.
$$
The same formula for $TY,TZ$ gives $TX=TY=TZ$. Hence $T=S$.

For the parallelism step we use the cyclic order only through the crossing of
the diagonals in each of $ABCD,CDEF,EFAB$. If $U=AC\cap BD$, the intersecting
chords theorem gives $UA\cdot UC=UB\cdot UD$. The triangles $UAB$ and $UDC$
are similar, and $AB=CD$ makes them congruent. Thus $UA=UD$ and $UB=UC$,
giving $AD\parallel BC$.
-/

open EuclideanGeometry
open scoped Affine RealInnerProductSpace

namespace Bariz.Turkey.JTST2026.P3

public abbrev Point := EuclideanSpace ℝ (Fin 2)
variable {A B C D E F O K S U X Y Z : Point}

/-- The diagonals of four successive vertices cross inside both segments. -/
@[expose] public def Cross (A B C D : Point) : Prop :=
  ∃ U, Sbtw ℝ A U C ∧ Sbtw ℝ B U D

@[expose] public def Intersection (X A B C D : Point) : Prop :=
  ∀ T, T ∈ line[ℝ, A, B] ∧ T ∈ line[ℝ, C, D] ↔ T = X

public structure Figure (A B C D E F O K X Y Z S : Point) : Prop where
  circle : ∃ r, dist A O = r ∧ dist B O = r ∧ dist C O = r ∧
    dist D O = r ∧ dist E O = r ∧ dist F O = r
  order : Cross A B C D ∧ Cross C D E F ∧ Cross E F A B
  distinct : A ≠ B
  lengths : dist A B = dist C D ∧ dist C D = dist E F
  concurrent : K ∈ line[ℝ, A, D] ∧ K ∈ line[ℝ, B, E] ∧ K ∈ line[ℝ, C, F]
  vertices : Intersection X A F B C ∧ Intersection Y B C D E ∧ Intersection Z D E F A
  triangle : X ≠ Y ∧ Y ≠ Z ∧ Z ≠ X
  center : dist X S = dist Y S ∧ dist Y S = dist Z S

lemma along (h : X ∈ line[ℝ, A, B]) : ∃ r : ℝ, X - A = r • (B - A) := by
  rw [← vsub_vadd X A, vadd_left_mem_affineSpan_pair] at h
  exact h.imp fun _ e => e.symm

/-- Signed power of U, using the directed ratio UA/UC. -/
lemma power (h : Sbtw ℝ A U C) (r : dist A O = dist C O) :
    ∃ t : ℝ, A - U = t • (C - U) ∧ t * ‖C - U‖ ^ 2 = ‖O - U‖ ^ 2 - dist C O ^ 2 := by
  have col : A ∈ line[ℝ, U, C] :=
    h.wbtw.collinear.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) h.right_ne.symm
  obtain ⟨t, ht⟩ := along col
  have ne : t ≠ 1 := by
    intro e
    rw [e, one_smul] at ht
    exact h.left_ne_right (sub_left_inj.mp ht)
  have eq := congrArg (· ^ 2) r
  simp only [dist_eq_norm, ← sub_sub_sub_cancel_right A O U,
    ← sub_sub_sub_cancel_right C O U, ht, norm_sub_sq_real, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left] at eq
  refine ⟨t, ht, ?_⟩
  rw [dist_eq_norm, ← sub_sub_sub_cancel_right C O U]
  simp only [norm_sub_sq_real]
  apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
  linear_combination eq

/-- Intersecting chords give AB² = st · CD², so st = 1 and AD ∥ BC. -/
lemma parallel_chords (h : Cross A B C D) (ac : dist A O = dist C O)
    (bd : dist B O = dist D O) (cd : dist C O = dist D O)
    (eq : dist A B = dist C D) (ne : C ≠ D) :
    ∃ t : ℝ, D - A = t • (C - B) := by
  obtain ⟨U, ha, hb⟩ := h
  obtain ⟨s, hs, ps⟩ := power ha ac
  obtain ⟨t, ht, pt⟩ := power hb bd
  rw [cd] at ps
  have scale : dist A B ^ 2 = s * t * dist C D ^ 2 := by
    rw [dist_eq_norm, dist_eq_norm, ← sub_sub_sub_cancel_right A B U,
      ← sub_sub_sub_cancel_right C D U, hs, ht, norm_sub_sq_real, norm_sub_sq_real]
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left,
      real_inner_smul_right]
    linear_combination (s - t) * (ps - pt)
  rw [eq] at scale
  have st : s * t = 1 := mul_right_cancel₀ (pow_ne_zero 2 (dist_ne_zero.mpr ne))
    (scale.symm.trans (one_mul _).symm)
  refine ⟨-s, ?_⟩
  rw [← sub_sub_sub_cancel_right D A U, ← sub_sub_sub_cancel_right C B U, hs, ht,
    neg_smul, smul_sub s (C - U), smul_smul, st, one_smul]
  abel

/-- Translate a diagonal along a parallel chord. This produces two vertices
of the triangle of extended sides. -/
lemma translate (hk : K ∈ line[ℝ, A, D]) (h : ∃ t : ℝ, D - A = t • (C - B)) :
    A + B - K ∈ line[ℝ, B, C] ∧ C + D - K ∈ line[ℝ, B, C] := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨u, hu⟩ := along hk
  rw [ht, smul_smul] at hu
  constructor
  · rw [← vsub_vadd (A + B - K) B, vadd_left_mem_affineSpan_pair]
    refine ⟨-(u * t), ?_⟩
    rw [vsub_eq_sub, vsub_eq_sub, neg_smul, ← hu]
    abel
  · rw [← vsub_vadd (C + D - K) B, vadd_left_mem_affineSpan_pair]
    refine ⟨1 + t - u * t, ?_⟩
    rw [vsub_eq_sub, vsub_eq_sub, sub_smul, add_smul, one_smul, ← ht, ← hu]
    abel

/-- For the reflection T of K in O we have TX² = 4r² - AB². -/
lemma reflected_length {r : ℝ} (x : A + B - K = X) (ha : dist A O = r)
    (hb : dist B O = r) : dist X (O + O - K) ^ 2 = 4 * r ^ 2 - dist A B ^ 2 := by
  rw [← x, dist_eq_norm, dist_eq_norm,
    show A + B - K - (O + O - K) = A - O + (B - O) by abel,
    ← sub_sub_sub_cancel_right A B O, norm_add_sq_real, norm_sub_sq_real (A - O) (B - O),
    ← dist_eq_norm, ← dist_eq_norm, ha, hb]
  ring

/-- The stronger midpoint conclusion in the author's statement. -/
public theorem midpoint_result (h : Figure A B C D E F O K X Y Z S) :
    O = midpoint ℝ K S := by
  obtain ⟨r, a, b, c, d, e, f⟩ := h.circle
  obtain ⟨u, v, w⟩ := h.order
  obtain ⟨g, j⟩ := h.lengths
  obtain ⟨ad, be, cf⟩ := h.concurrent
  have cd := dist_ne_zero.mp (g ▸ dist_ne_zero.mpr h.distinct)
  have ef := dist_ne_zero.mp (j ▸ dist_ne_zero.mpr cd)
  have bc := translate ad (parallel_chords u (a.trans c.symm) (b.trans d.symm)
    (c.trans d.symm) g cd)
  have de := translate cf (parallel_chords v (c.trans e.symm) (d.trans f.symm)
    (e.trans f.symm) j ef)
  rw [AffineSubspace.affineSpan_pair_comm] at be
  have fa := translate be (parallel_chords w (e.trans a.symm) (f.trans b.symm)
    (a.trans b.symm) (g.trans j).symm h.distinct)
  obtain ⟨x, y, z⟩ := h.vertices
  have hx := (x _).mp ⟨by rw [AffineSubspace.affineSpan_pair_comm]; exact fa.2, bc.1⟩
  have hy := (y _).mp ⟨bc.2, de.1⟩
  have hz := (z _).mp ⟨de.2, fa.1⟩
  have tx := reflected_length hx a b
  have ty := reflected_length hy c d
  have tz := reflected_length hz e f
  rw [g] at tx
  rw [← j] at tz
  have xy := (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (ty.trans tx.symm)
  have xz := (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (tz.trans tx.symm)
  have center : S = O + O - K := by
    by_contra ne
    have hd : Module.finrank ℝ Point = 2 := by simp [Point]
    exact (eq_of_dist_eq_of_dist_eq_of_finrank_eq_two hd ne h.triangle.1 rfl
      h.center.1.symm (h.center.1.trans h.center.2).symm rfl xy xz).elim
      h.triangle.2.2 h.triangle.2.1.symm
  rw [center, midpoint_eq_smul_add, invOf_eq_inv]
  module

public theorem solution (h : Figure A B C D E F O K X Y Z S) :
    Collinear ℝ ({K, O, S} : Set Point) := by
  rw [midpoint_result h]
  exact (wbtw_midpoint ℝ K S).collinear

end Bariz.Turkey.JTST2026.P3
