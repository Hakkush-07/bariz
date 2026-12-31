module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2016, Problem 8

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1225650p6159676)

## Restatement

All the interior angles of a convex $n$-gon $A_1A_2\ldots A_n$ are obtuse,
where $n\ge5$. For each $i$, let $O_i$ be the circumcenter of
$A_{i-1}A_iA_{i+1}$, with indices taken cyclically. Prove that the closed
path $O_1O_2\ldots O_n$ cannot be a convex $n$-gon.

## Solution

Suppose the centers form a convex $n$-gon. Write $\alpha_i,\beta_i$ for
the interior angles at $A_i,O_i$, respectively. Since $O_iO_{i+1}$ is
perpendicular to $A_iA_{i+1}$, we have
$$
\beta_i=\alpha_i\quad\text{or}\quad\beta_i=180^\circ-\alpha_i.
$$
As $\alpha_i>90^\circ$, we get $\beta_i\le\alpha_i$. The two angle sums
are equal, so equality must hold at every vertex.

Orient the original polygon counterclockwise. Both $O_i$ and $O_{i+1}$
are to the left of $A_iA_{i+1}$, since the angles opposite this common
chord in their triangles are acute. Thus of the two centers, the one with
larger circumradius is farther to the left. Their radii cannot be equal,
since then the centers would coincide.

Take $i$ with maximal circumradius. Both $O_{i-1}$ and $O_{i+1}$ lie
closer to their respective common chords than $O_i$ does. Hence the
vectors $\overrightarrow{O_{i-1}O_i}$ and $\overrightarrow{O_iO_{i+1}}$
come from rotating the corresponding side directions by $90^\circ$
in opposite senses. Thus $\beta_i=180^\circ-\alpha_i$, a contradiction.
$\square$

## Formalization

Use cyclic indices and let $s_i=A_iA_{i+1}$. Let $u_i,v_i$ be the signed
distances of $O_i$ to the incoming and outgoing sides, positive on the
left. In local coordinates with $A_i$ at the origin and the incoming
edge pointing to the right, the two perpendicular bisectors give
$$
O_i=(-s_{i-1}/2,u_i)
=\frac{s_i}2(-\cos\alpha_i,\sin\alpha_i)+v_i(-\sin\alpha_i,-\cos\alpha_i).
$$
We derive positivity and compare the radii in these coordinates. For the
center path we use the dot product formula for its interior angles and
the necessary angle sum for a convex polygon.
-/

namespace Bariz.Turkey.TST2016.P8

open Finset Real

variable {n : ℕ} [NeZero n]

public structure Polygon (s α u v : Fin n → ℝ) : Prop where
  sides : ∀ i, 0 < s i
  obtuse : ∀ i, π / 2 < α i
  convex : ∀ i, α i < π
  total : ∑ i, α i = (n - 2 : ℝ) * π
  centerX : ∀ i, -s (i - 1) / 2 = -s i / 2 * cos (α i) - v i * sin (α i)
  centerY : ∀ i, u i = s i / 2 * sin (α i) - v i * cos (α i)

/-- Signed length of OᵢOᵢ₊₁ along the left normal. -/
@[expose] public noncomputable def step (u v : Fin n → ℝ) (i : Fin n) : ℝ :=
  u (i + 1) - v i

/-- Necessary conditions for convexity of the center path. The dot product
uses the two unit normals in the local frame from the solution. -/
public structure ConvexCenters (α u v β : Fin n → ℝ) : Prop where
  lengths : ∀ i, step u v i ≠ 0
  angles : ∀ i, β i ∈ Set.Icc 0 π
  total : ∑ i, β i = (n - 2 : ℝ) * π
  dot : ∀ i, cos (β i) * (|step u v (i - 1)| * |step u v i|) =
    (-step u v (i - 1)) * (-cos (α i) * step u v i)

variable {s α u v β : Fin n → ℝ}

private lemma signs (h : Polygon s α u v) (i : Fin n) :
    cos (α i) < 0 ∧ 0 < u i ∧ 0 < v i := by
  have c := cos_neg_of_pi_div_two_lt_of_lt (h.obtuse i) (by linarith [h.convex i, pi_pos])
  have sn := sin_pos_of_pos_of_lt_pi (by linarith [h.obtuse i, pi_pos]) (h.convex i)
  have hv : 0 < v i := by
    apply pos_of_mul_pos_left _ sn.le
    linarith [h.centerX i, h.sides (i - 1), mul_neg_of_pos_of_neg (h.sides i) c]
  refine ⟨c, ?_, hv⟩
  linarith [h.centerY i, mul_pos (h.sides i) sn, mul_neg_of_pos_of_neg hv c]

private lemma radius (h : Polygon s α u v) (i : Fin n) :
    (s (i - 1) / 2) ^ 2 + u i ^ 2 = (s i / 2) ^ 2 + v i ^ 2 := by
  rw [← neg_sq (s (i - 1) / 2), ← neg_div, h.centerX, h.centerY]
  linear_combination ((s i / 2) ^ 2 + v i ^ 2) * sin_sq_add_cos_sq (α i)

private lemma uniform (h : Polygon s α u v) (g : ConvexCenters α u v β) (i : Fin n) :
    step u v (i - 1) * step u v i > 0 := by
  have dot (j : Fin n) : cos (β j) * |step u v (j - 1) * step u v j| =
      cos (α j) * (step u v (j - 1) * step u v j) := by
    rw [abs_mul, g.dot]
    ring
  have bound (j : Fin n) : β j ≤ α j := by
    by_contra! bad
    have strict := strictAntiOn_cos (show α j ∈ Set.Icc 0 π from
      ⟨by linarith [h.obtuse j, pi_pos], (h.convex j).le⟩) (g.angles j) bad
    have a := mul_lt_mul_of_pos_right strict
      (abs_pos.mpr (mul_ne_zero (g.lengths (j - 1)) (g.lengths j)))
    rw [dot] at a
    exact a.not_ge (mul_le_mul_of_nonpos_left (le_abs_self _) (signs h j).1.le)
  have equal := (sum_eq_sum_iff_of_le (s := univ) (fun j _ => bound j)).mp
    (g.total.trans h.total.symm) i (mem_univ _)
  have same := dot i
  rw [equal, mul_right_inj' (signs h i).1.ne] at same
  exact same ▸ abs_pos.mpr (mul_ne_zero (g.lengths (i - 1)) (g.lengths i))

public theorem solution (_hn : 5 ≤ n) (h : Polygon s α u v) :
    ¬ ∃ β, ConvexCenters α u v β := by
  rintro ⟨β, g⟩
  let R (i : Fin n) := (s i / 2) ^ 2 + v i ^ 2
  obtain ⟨i, _, hi⟩ := univ.exists_max_image R univ_nonempty
  have prev : 0 ≤ step u v (i - 1) := by
    have b := hi (i - 1) (mem_univ _)
    dsimp [R] at b
    rw [← radius h i] at b
    rw [step, sub_add_cancel]
    nlinarith [(signs h i).2.1, (signs h (i - 1)).2.2]
  have next : step u v i ≤ 0 := by
    have b := hi (i + 1) (mem_univ _)
    dsimp [R] at b
    rw [← radius h (i + 1), add_sub_cancel_right] at b
    rw [step]
    nlinarith [(signs h (i + 1)).2.1, (signs h i).2.2]
  exact (uniform h g i).not_ge (mul_nonpos_of_nonneg_of_nonpos prev next)

end Bariz.Turkey.TST2016.P8
