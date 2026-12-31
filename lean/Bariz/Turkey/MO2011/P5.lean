module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Turkey Mathematical Olympiad 2011, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h450640p2535027)

## Restatement

Let $M,N$ be two regular polygonal regions. Let $K$ consist of the midpoints
of all segments $AB$ with $A\in M$ and $B\in N$. Determine when $K$ is
also a regular polygonal region.

## Solution

**Answer.** The two polygons must have the same number $m$ of sides. Either
they have the same outward normals, or they have equal side lengths and one
is obtained from the other by a rotation of $180^\circ/m$ about its center
followed by a translation.

Fix a unit vector $u$ and push a line perpendicular to $u$ as far as possible
in direction $u$ while it still meets $K$. A midpoint lies on this line
precisely when its two endpoints lie on the corresponding supporting lines
of $M,N$. Thus the length cut out on the line is the average of the two
lengths cut out on the original polygons, counting a single point as length
zero. In particular the set of outward normals of $K$ is the union of those
of $M$ and $N$.

Suppose $K$ is regular. If some normal is common, its side is longer than
any side coming from just one polygon. Hence all normals are common.
Otherwise the side lengths of $M,N$ must agree. The normals of each
polygon are equally spaced among the normals of $K$. If $K$ has $s$
sides, each polygon therefore has at most $s/2$ sides, and the two counts
sum to $s$. Both counts must be $s/2$, so the two sets of normals alternate.
Conversely in either case the normals of $K$ are equally spaced and all
sides have the same length. $\square$
-/

namespace Bariz.Turkey.MO2011.P5

open Complex ComplexConjugate

noncomputable section

/-- Rotate the supporting line with unit normal u to a vertical line.
The real coordinate is its height and the imaginary coordinates give the segment. -/
@[expose] public def Faces (P V : Set ℂ) (u : ℂ) (w : ℝ) : Prop :=
  ∃ a ∈ V, ∃ b ∈ V,
    (conj u * b).re = (conj u * a).re ∧
    (∀ x ∈ P, (conj u * x).re ≤ (conj u * a).re) ∧
    (∀ x ∈ P, (conj u * x).re = (conj u * a).re →
      (conj u * a).im ≤ (conj u * x).im ∧ (conj u * x).im ≤ (conj u * b).im) ∧
    w = (conj u * b).im - (conj u * a).im

/-- A finite set of at least three unit normals is equally spaced if every
rotation carrying one to another preserves the set. -/
public structure Spaced (D : Set ℂ) : Prop where
  finite : D.Finite
  three : ∃ a ∈ D, ∃ b ∈ D, ∃ c ∈ D, a ≠ b ∧ b ≠ c ∧ c ≠ a
  unit : ∀ a ∈ D, normSq a = 1
  rotate : ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, a * b / c ∈ D

open Classical in
@[expose] public def width (D : Set ℂ) (d : ℝ) (u : ℂ) : ℝ :=
  if u ∈ D then d else 0

/-- A convex polygon has a finite vertex set supplying the endpoints of
every supporting face. Regularity means equal sides and equally spaced normals. -/
public structure Regular (P D : Set ℂ) (d : ℝ) : Prop where
  convex : ∀ a ∈ P, ∀ b ∈ P, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → t * a + (1 - (t : ℂ)) * b ∈ P
  vertices : ∃ V : Set ℂ, V.Finite ∧ V ⊆ P ∧
    ∀ u, normSq u = 1 → Faces P V u (width D d u)
  spaced : Spaced D
  pos : 0 < d

@[expose] public def midpoints (M N : Set ℂ) : Set ℂ :=
  {z | ∃ x ∈ M, ∃ y ∈ N, z = (x + y) / 2}

variable {M N D E V W : Set ℂ} {u : ℂ} {d e : ℝ}

private lemma uniqueWidth (v : V ⊆ M) (w : W ⊆ M)
    (h : Faces M V u d) (k : Faces M W u e) : d = e := by
  obtain ⟨a, ha, b, hb, ab, top, side, rfl⟩ := h
  obtain ⟨x, hx, y, hy, xy, top', side', rfl⟩ := k
  have eq := le_antisymm (top' a (v ha)) (top x (w hx))
  rw [le_antisymm (side x (w hx) eq.symm).1 (side' a (v ha) eq).1,
    le_antisymm (side' b (v hb) (ab.trans eq)).2 (side y (w hy) (xy.trans eq.symm)).2]

private lemma avgRe (x y : ℂ) :
    (conj u * ((x + y) / 2)).re = ((conj u * x).re + (conj u * y).re) / 2 := by
  rw [← mul_div_assoc, mul_add, div_ofNat_re, add_re]

private lemma avgIm (x y : ℂ) :
    (conj u * ((x + y) / 2)).im = ((conj u * x).im + (conj u * y).im) / 2 := by
  rw [← mul_div_assoc, mul_add, div_ofNat_im, add_im]

private lemma average (h : Faces M V u d) (k : Faces N W u e) :
    Faces (midpoints M N) (midpoints V W) u ((d + e) / 2) := by
  obtain ⟨a, ha, b, hb, ab, top, side, rfl⟩ := h
  obtain ⟨x, hx, y, hy, xy, top', side', rfl⟩ := k
  refine ⟨_, ⟨a, ha, x, hx, rfl⟩, _, ⟨b, hb, y, hy, rfl⟩, ?_, ?_, ?_, ?_⟩
  · rw [avgRe, avgRe, ab, xy]
  · rintro _ ⟨s, hs, t, ht, rfl⟩
    rw [avgRe, avgRe]
    linarith [top s hs, top' t ht]
  · rintro _ ⟨s, hs, t, ht, rfl⟩ hst
    rw [avgRe, avgRe] at hst
    have h₁ := side s hs (by linarith [top s hs, top' t ht])
    have h₂ := side' t ht (by linarith [top s hs, top' t ht])
    rw [avgIm, avgIm, avgIm]
    constructor <;> linarith
  · rw [avgIm, avgIm]
    ring

private lemma vertices (h : Regular M D d) (k : Regular N E e) :
    ∃ U : Set ℂ, U.Finite ∧ U ⊆ midpoints M N ∧
      ∀ u, normSq u = 1 → Faces (midpoints M N) U u ((width D d u + width E e u) / 2) := by
  obtain ⟨V, vf, vs, hv⟩ := h.vertices
  obtain ⟨W, wf, ws, hw⟩ := k.vertices
  refine ⟨midpoints V W, ?_, ?_, fun u hu ↦ average (hv u hu) (hw u hu)⟩
  · apply ((vf.prod wf).image (fun p : ℂ × ℂ ↦ (p.1 + p.2) / 2)).subset
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact ⟨(a,b), ⟨ha,hb⟩, rfl⟩
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, vs ha, b, ws hb, rfl⟩

private lemma Spaced.ne (h : Spaced D) (hu : u ∈ D) : u ≠ 0 :=
  normSq_pos.mp (by rw [h.unit u hu]; exact one_pos)

private lemma Spaced.point (h : Spaced D) : ∃ x, x ∈ D := by
  obtain ⟨a, ha, _⟩ := h.three
  exact ⟨a, ha⟩

/-- The rotation taking any normal of D to one of E exchanges the two sets.
For regular m-gons this says their directions differ by a half-step. -/
@[expose] public def Swaps (D E : Set ℂ) : Prop :=
  ∀ x ∈ D, ∀ y ∈ E, (∀ z ∈ D, y * z / x ∈ E) ∧ (∀ z ∈ E, y * z / x ∈ D)

@[expose] public def Alternate (D E : Set ℂ) : Prop :=
  Disjoint D E ∧ Swaps D E ∧ Swaps E D

private lemma swaps (h : Spaced D) (k : Spaced E) (s : Spaced (D ∪ E)) (dis : Disjoint D E) :
    Swaps D E := by
  intro x hx y hy
  have nx := h.ne hx
  have ny := k.ne hy
  constructor
  · intro z hz
    rcases s.rotate y (.inr hy) z (.inl hz) x (.inl hx) with bad | good
    · have nz := h.ne hz
      have t := h.rotate _ bad x hx z hz
      rw [show y * z / x * x / z = y by field_simp] at t
      exact (Set.disjoint_left.mp dis t hy).elim
    · exact good
  · intro z hz
    rcases s.rotate y (.inr hy) z (.inr hz) x (.inl hx) with good | bad
    · exact good
    · have nz := k.ne hz
      have t := k.rotate y hy z hz _ bad
      rw [show y * z / (y * z / x) = x by field_simp] at t
      exact (Set.disjoint_left.mp dis hx t).elim

private lemma unionSpaced (h : Spaced D) (k : Spaced E) (alt : Alternate D E) :
    Spaced (D ∪ E) := by
  obtain ⟨_, s, t⟩ := alt
  refine ⟨h.finite.union k.finite, ?_, ?_, ?_⟩
  · obtain ⟨a, ha, b, hb, c, hc, ne⟩ := h.three
    exact ⟨a, .inl ha, b, .inl hb, c, .inl hc, ne⟩
  · rintro x (hx | hx)
    · exact h.unit x hx
    · exact k.unit x hx
  rintro x (hx | hx) y (hy | hy) z (hz | hz)
  · exact .inl (h.rotate x hx y hy z hz)
  · exact .inr ((t z hz x hx).2 y hy)
  · rw [mul_comm]
    exact .inr ((s z hz y hy).1 x hx)
  · exact .inl ((t z hz x hx).1 y hy)
  · exact .inr ((s z hz x hx).1 y hy)
  · rw [mul_comm]
    exact .inl ((t z hz y hy).1 x hx)
  · exact .inl ((s z hz x hx).2 y hy)
  · exact .inr (k.rotate x hx y hy z hz)

private lemma makeRegular {U : Set ℂ} {r : ℝ} (h : Regular M D d) (k : Regular N E e)
    (space : Spaced U) (hr : 0 < r)
    (hw : ∀ u, (width D d u + width E e u) / 2 = width U r u) :
    Regular (midpoints M N) U r := by
  refine ⟨?_, ?_, space, hr⟩
  · rintro _ ⟨a, ha, b, hb, rfl⟩ _ ⟨x, hx, y, hy, rfl⟩ t ht ht'
    exact ⟨_, h.convex a ha x hx t ht ht', _, k.convex b hb y hy t ht ht', by ring⟩
  · obtain ⟨V, vf, vs, hv⟩ := vertices h k
    exact ⟨V, vf, vs, fun u hu ↦ hw u ▸ hv u hu⟩

private lemma normals {U : Set ℂ} {r : ℝ} (h : Regular M D d) (k : Regular N E e)
    (p : Regular (midpoints M N) U r)
    (hw : ∀ u, normSq u = 1 → (width D d u + width E e u) / 2 = width U r u) :
    U = D ∪ E := by
  have hd := h.pos
  have he := k.pos
  have hr := p.pos
  ext u
  constructor
  · intro hu
    by_contra no
    have h₁ : u ∉ D := fun h₀ ↦ no (.inl h₀)
    have h₂ : u ∉ E := fun h₀ ↦ no (.inr h₀)
    have eq := hw u (p.spaced.unit u hu)
    simp only [width, ite_eq_left hu, ite_eq_right h₁, ite_eq_right h₂] at eq
    linarith
  · intro hu
    have unit : normSq u = 1 := hu.elim (h.spaced.unit u) (k.spaced.unit u)
    by_contra no
    have eq := hw u unit
    simp only [width, ite_eq_right no] at eq
    rcases hu with hu | hu <;> rw [ite_eq_left hu] at eq <;> split at eq <;> linarith

public theorem solution (h : Regular M D d) (k : Regular N E e) :
    (∃ U r, Regular (midpoints M N) U r) ↔ D = E ∨ (d = e ∧ Alternate D E) := by
  constructor
  · rintro ⟨U, r, p⟩
    obtain ⟨V, _, vs, hv⟩ := vertices h k
    obtain ⟨W, _, ws, hw⟩ := p.vertices
    have eq := fun u hu ↦ uniqueWidth vs ws (hv u hu) (hw u hu)
    obtain rfl := (normals h k p eq).symm
    have hd := h.pos
    have he := k.pos
    by_cases dis : Disjoint D E
    · right
      refine ⟨?_, dis, swaps h.spaced k.spaced p.spaced dis,
        swaps k.spaced h.spaced (by rw [Set.union_comm]; exact p.spaced) dis.symm⟩
      obtain ⟨x, hx⟩ := h.spaced.point
      obtain ⟨y, hy⟩ := k.spaced.point
      have ex := eq x (h.spaced.unit x hx)
      have ey := eq y (k.spaced.unit y hy)
      have nx := Set.disjoint_left.mp dis hx
      have ny := Set.disjoint_left.mp dis.symm hy
      simp [width, hx, hy, nx, ny] at ex ey
      linarith
    · left
      obtain ⟨x, dx, ex⟩ := Set.not_disjoint_iff.mp dis
      have both := eq x (h.spaced.unit x dx)
      simp only [width, Set.mem_union, dx, ex, true_or, ite_true] at both
      ext y
      constructor
      · intro dy
        by_contra ey
        have single := eq y (h.spaced.unit y dy)
        simp [width, dy, ey] at single
        linarith
      · intro ey
        by_contra dy
        have single := eq y (k.spaced.unit y ey)
        simp [width, dy, ey] at single
        linarith
  · rintro (rfl | ⟨rfl, alt⟩)
    · refine ⟨D, (d + e) / 2, makeRegular h k h.spaced (half_pos (add_pos h.pos k.pos)) ?_⟩
      intro u
      by_cases hu : u ∈ D <;> simp [width, hu]
    · refine ⟨D ∪ E, d / 2, makeRegular h k (unionSpaced h.spaced k.spaced alt)
        (half_pos h.pos) ?_⟩
      intro u
      by_cases du : u ∈ D
      · have eu := Set.disjoint_left.mp alt.1 du
        simp [width, du, eu]
      · by_cases eu : u ∈ E <;> simp [width, du, eu]

end

end Bariz.Turkey.MO2011.P5
