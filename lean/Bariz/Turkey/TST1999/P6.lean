module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 1999, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h486994p2728787)

## Restatement

The outer region of a parabola is the union of all lines disjoint
from it. The inner region is the complement of the outer region.
Show that finitely many inner regions cannot cover the plane.

## Solution

Write a parabola as $V=U^2$ using independent affine coordinates
$U,V$. Any point $P$ with $V(P)<U(P)^2$ is in its outer region.
Indeed, the line through $P$ given by
$$
V-V(P)=2U(P)(U-U(P))
$$
misses the parabola, since an intersection would imply
$(U-U(P))^2=V(P)-U(P)^2<0$.

Choose a direction $(1,k)$ parallel to none of the finitely many
axes. Along the ray $P=(t,kt)$ each $U$ has nonzero slope, so
$U(P)^2-V(P)$ is quadratic with positive leading coefficient.
For sufficiently large $t$ all these quadratics are positive at
once. The resulting point lies outside every inner region. $\square$
-/

namespace Bariz.Turkey.TST1999.P6

public abbrev Point := ℝ × ℝ

public structure Parabola where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  f : ℝ
  independent : a * e - b * d ≠ 0

@[expose] public noncomputable def U (p : Parabola) (z : Point) :=
  p.a * z.1 + p.b * z.2 + p.c

@[expose] public noncomputable def V (p : Parabola) (z : Point) :=
  p.d * z.1 + p.e * z.2 + p.f

@[expose] public def outer (p : Parabola) (z : Point) :=
  ∃ m n : ℝ, (m ≠ 0 ∨ n ≠ 0) ∧
    ∀ w : Point, m * (w.1 - z.1) + n * (w.2 - z.2) = 0 → V p w ≠ U p w ^ 2

private lemma exterior (p : Parabola) (z : Point) (h : V p z < U p z ^ 2) : outer p z := by
  refine ⟨p.d - 2 * U p z * p.a, p.e - 2 * U p z * p.b, ?_, ?_⟩
  · by_cases eq : p.d - 2 * U p z * p.a = 0
    · right
      intro eq'
      apply p.independent
      linear_combination p.a * eq' - p.b * eq
    · exact Or.inl eq
  · intro w line hit
    have e : V p w - V p z = 2 * U p z * (U p w - U p z) := by
      unfold U V at *
      linear_combination line
    linarith [sq_nonneg (U p w - U p z)]

private lemma eventual (a b c d : ℝ) (ha : a ≠ 0) :
    ∃ x : ℝ, ∀ t > x, c * t + d < (a * t + b) ^ 2 := by
  refine ⟨max 1 ((c - 2 * a * b + |d|) / a ^ 2), ?_⟩
  intro t ht
  obtain ⟨one, bound⟩ := max_lt_iff.mp ht
  have pos : 0 < t := by linarith
  have below := (div_lt_iff₀ (sq_pos_of_ne_zero ha)).mp bound
  have absd : d ≤ |d| * t := (le_abs_self _).trans
    (le_mul_of_one_le_right (abs_nonneg _) one.le)
  linarith [mul_lt_mul_of_pos_right below pos, sq_nonneg b]

public theorem solution {ι : Type} [Finite ι] (p : ι → Parabola) :
    ∃ z : Point, ∀ i, outer (p i) z := by
  obtain ⟨K, hk⟩ := (Set.finite_range fun i => -(p i).a / (p i).b).bddAbove
  let k := K + 1
  have slope (i : ι) : (p i).a + (p i).b * k ≠ 0 := by
    intro z
    by_cases hb : (p i).b = 0
    · have ha : (p i).a = 0 := by rw [hb] at z; linarith
      exact (p i).independent (by rw [ha, hb]; ring)
    · have le : k ≤ K := hk ⟨i, (div_eq_iff hb).mpr (by linarith)⟩
      unfold k at le
      linarith
  choose x hx using fun i => eventual _ (p i).c ((p i).d + (p i).e * k) (p i).f (slope i)
  obtain ⟨t, ht⟩ := (Set.finite_range x).bddAbove
  refine ⟨(t + 1, k * (t + 1)), ?_⟩
  intro i
  apply exterior
  have h := hx i (t + 1) (by linarith [show x i ≤ t from ht ⟨i, rfl⟩])
  dsimp [U, V]
  linear_combination h

end Bariz.Turkey.TST1999.P6
