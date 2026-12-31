module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Bounds.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2025, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3529930p34307852) ·
[Author's solution](https://hakan-karakus.com/problems#2025-turkiye-tst-p5)

## Restatement

Let $P$ be a simple polygon formed by unit edges of an infinite chessboard.
For $i=1,2,3$, let $a_i$ be the number of unit squares, inside or outside $P$,
with exactly $i$ edges on its boundary. Find the largest real number $k$ such
that $a_1+a_2>ka_3$ for every such polygon.

## Solution

**Answer.** $k=\dfrac{1}{2}$.

We first show that $2(a_1+a_2)>a_3$ for every polygon $P$. Call two unit cells
*$P$-neighbors* if they share a side belonging to the boundary of $P$. Call a unit
cell *good* if it shares three sides with the boundary of $P$, and *bad* if it shares
one or two. For a good cell, the three boundary sides form a path. Consider the middle
side of this path. The other unit cell containing that side must be bad, since $P$
does not intersect itself and exactly two boundary edges meet at each boundary vertex.
Thus every good cell has at least one bad $P$-neighbor. Conversely, a bad cell has at
most two $P$-neighbors. Let $s$ be the number of ordered pairs $(C_1,C_2)$ in which
$C_1$ is good, $C_2$ is bad, and the two cells are $P$-neighbors.

Since there are $a_3$ good cells and each has at least one bad neighbor, $s\geq a_3$.
Since each bad cell has at most two $P$-neighbors, $s\leq2(a_1+a_2)$. Equality cannot
hold in the latter inequality. Otherwise, every bad cell would have exactly two
$P$-neighbors, forcing $a_1=0$. But consider the highest horizontal grid line meeting
the polygon. The row immediately above it contains a cell sharing exactly one side
with the boundary of $P$, so $a_1>0$. Therefore,
$$
2(a_1+a_2)>s\geq a_3,
$$
as desired.

We now show that $\dfrac{a_1+a_2}{a_3}$ can be arbitrarily close to $\dfrac12$.
Consider the construction below.

![The repeating layers of the grid polygon](../../../../static/figures/tst2025-p5.png)

Expand it horizontally by adding copies and vertically by adding layers. For a figure
with $n$ horizontal copies, each added layer changes the triple by
$$
(\Delta a_1,\Delta a_2,\Delta a_3)=(2,2n-1,4n).
$$
Thus, starting from some initial triple $(a,b,c)$, after adding $M$ layers we obtain
$$
(a_1,a_2,a_3)=(a+2M,b+(2n-1)M,c+4nM).
$$
For fixed $n$, letting $M$ grow makes the ratio approach $\dfrac{2n+1}{4n}$, and then
letting $n$ grow makes this quantity approach $\dfrac12$. Hence the greatest possible
value of $k$ is $\dfrac12$. $\square$

## Formalization

The answer is $1/2$. Count squares on both sides of the boundary.

Each square with three boundary edges sends a mark across the middle one,
opposite its missing edge. At either end of this middle edge the polygon already
uses two edges. Hence the receiving square has no boundary edge perpendicular to
the shared edge. It has just one or two boundary edges, and it receives at most
one mark per such edge. Therefore
$$
a_3\le a_1+2a_2.
$$
A highest square touching a boundary edge can only touch along its bottom.
Indeed, a vertical edge would have to continue at its upper endpoint along
an edge of a square in the next row. Thus $a_1>0$, giving the strict inequality.

### Sharpness

Take a comb with $n+1$ teeth, each $2(n+1)$ rows high, joined by a solid strip
of height one. Each tooth alternates between widths three and one. For $n=2$
the interior squares are marked with `#`.

```text
.#...#...#.
###.###.###
.#...#...#.
###.###.###
.#...#...#.
###.###.###
###########
```

Start column numbers at zero and put the strip in row $-1$. In columns
$0,\ldots,4n-1$ and rows $1,\ldots,2n$, each block of four columns and two rows
has the following numbers of boundary edges.

```text
even row    3 0 3 2
odd row     3 2 3 0
```

This gives at least $4n^2$ squares with three edges and $2n^2$ with none.
A window of $(4n+5)(2n+5)$ squares covers the comb and its one-square margin.
Even counting every remaining square towards $a_1+a_2$, we get
$$
a_1+a_2\le (4n+5)(2n+5)-6n^2=2n^2+30n+25.
$$
For $k>1/2$, choose an integer $n>55/(4k-2)$. Then
$30n+25\le 55n<(4k-2)n^2$, so $a_1+a_2<4kn^2\le ka_3$.

### Grid model

A finite nonempty connected set of grid edges with degree two at every used
vertex is a simple cycle. Unit grid edges can only meet at vertices.
To check connectivity, color the vertices in two colors with the endpoints of
each edge the same color. The whole boundary must then be one color. Otherwise
the two colors separate components, and conversely any one component could
be colored separately. For the comb, follow both sides of each tooth to the
top edge, then follow the short edges between teeth and the bottom strip.
-/

namespace Bariz.Turkey.TST2025.P5

open Finset

/-- Indicators of the unit edges going right and up from each lattice point. -/
public structure Boundary where
  h : ℤ → ℤ → ℕ
  v : ℤ → ℤ → ℕ

/-- The number of edges at a vertex. -/
@[expose] public def Boundary.degree (B : Boundary) (x y : ℤ) : ℕ :=
  B.h x y + B.h (x - 1) y + B.v x y + B.v x (y - 1)

/-- The number of boundary edges of the square with lower left corner (x,y). -/
@[expose] public def Boundary.sides (B : Boundary) (x y : ℤ) : ℕ :=
  B.h x y + B.h x (y + 1) + B.v x y + B.v (x + 1) y

/-- Every two-coloring that agrees across each edge must be constant on the
boundary. It suffices to test the starting endpoint of each rightward or upward edge. -/
@[expose] public def Boundary.Connected (B : Boundary) : Prop :=
  ∀ f : ℤ → ℤ → Bool,
    (∀ x y, B.h x y = 1 → f x y = f (x + 1) y) →
    (∀ x y, B.v x y = 1 → f x y = f x (y + 1)) →
    ∃ color, ∀ x y, B.h x y + B.v x y ≠ 0 → f x y = color

/-- A single simple cycle of grid edges. The window can be any finite set
covering the squares touching an edge, on either side of the boundary. -/
public structure Polygon extends Boundary where
  horizontal : ∀ x y, h x y ≤ 1
  vertical : ∀ x y, v x y ≤ 1
  simple : ∀ x y, toBoundary.degree x y = 0 ∨ toBoundary.degree x y = 2
  connected : toBoundary.Connected
  nonempty : ∃ x y, toBoundary.sides x y ≠ 0
  window : Finset (ℤ × ℤ)
  covers : ∀ x y, toBoundary.sides x y ≠ 0 → (x, y) ∈ window

@[expose] public def Polygon.cells (P : Polygon) (i : ℕ) : Finset (ℤ × ℤ) :=
  P.window.filter fun p => P.sides p.1 p.2 = i

/-- Count squares with i boundary edges. The window covers every such square
for positive i. We use i = 0 only to count untouched squares in this window. -/
@[expose] public def Polygon.a (P : Polygon) (i : ℕ) : ℕ := (P.cells i).card

@[expose] public def Works (k : ℝ) : Prop :=
  ∀ P : Polygon, k * P.a 3 < (P.a 1 : ℝ) + P.a 2

namespace Polygon

variable (P : Polygon)

lemma side_bounds (x y : ℤ) :
    P.h x y ≤ 1 ∧ P.h x (y + 1) ≤ 1 ∧ P.v x y ≤ 1 ∧ P.v (x + 1) y ≤ 1 :=
  ⟨P.horizontal _ _, P.horizontal _ _, P.vertical _ _, P.vertical _ _⟩

/-- A highest square meeting a boundary edge can only meet it along the bottom. -/
lemma one_pos : 0 < P.a 1 := by
  let touching := P.window.filter fun p => P.sides p.1 p.2 ≠ 0
  obtain ⟨s, t, edge⟩ := P.nonempty
  have exists_square : touching.Nonempty :=
    ⟨(s, t), mem_filter.mpr ⟨P.covers s t edge, edge⟩⟩
  obtain ⟨⟨x, y⟩, hp, highest⟩ := exists_max_image touching Prod.snd exists_square
  obtain ⟨win, used⟩ := mem_filter.mp hp
  have above (u : ℤ) : P.sides u (y + 1) = 0 := by
    by_contra ne
    have le : y + 1 ≤ y := highest (u, y + 1)
      (mem_filter.mpr ⟨P.covers _ _ ne, ne⟩)
    omega
  have left := P.simple x (y + 1)
  have right := P.simple (x + 1) (y + 1)
  have h₁ := above (x - 1)
  have h₂ := above x
  have h₃ := above (x + 1)
  have := P.side_bounds x y
  apply card_pos.mpr
  refine ⟨(x, y), mem_filter.mpr ⟨win, ?_⟩⟩
  simp only [Boundary.sides, Boundary.degree, add_sub_cancel_right] at used left right h₁ h₂ h₃ ⊢
  omega

/-- Across the middle of the three sides, the two perpendicular edges of
the next square are both absent. The shared edge is present. -/
lemma middle (x y : ℤ) (three : P.sides x y = 3) :
    (P.h x y = 0 → P.h x (y + 1) = 1 ∧ 1 ≤ P.sides x (y + 1) ∧ P.sides x (y + 1) ≤ 2) ∧
    (P.h x (y + 1) = 0 → P.h x y = 1 ∧ 1 ≤ P.sides x (y - 1) ∧ P.sides x (y - 1) ≤ 2) ∧
    (P.v x y = 0 → P.v (x + 1) y = 1 ∧ 1 ≤ P.sides (x + 1) y ∧ P.sides (x + 1) y ≤ 2) ∧
    (P.v (x + 1) y = 0 → P.v x y = 1 ∧ 1 ≤ P.sides (x - 1) y ∧ P.sides (x - 1) y ≤ 2) := by
  have bl := P.simple x y
  have br := P.simple (x + 1) y
  have tl := P.simple x (y + 1)
  have tr := P.simple (x + 1) (y + 1)
  have := P.side_bounds x y
  have := P.horizontal x (y + 1 + 1)
  have := P.horizontal x (y - 1)
  have := P.vertical (x + 1 + 1) y
  have := P.vertical (x - 1) y
  simp only [Boundary.sides, Boundary.degree, add_sub_cancel_right, sub_add_cancel]
    at three bl br tl tr ⊢
  omega

def low := P.cells 1 ∪ P.cells 2

/-- For one fixed direction, translation sends each square missing that side
to a distinct square with one or two sides, using the same side there. -/
lemma charge (e : ℤ → ℤ → ℕ) (dx dy : ℤ) (bit : ∀ x y, e x y ≤ 1)
    (send : ∀ x y, P.sides x y = 3 → e x y = 0 →
      e (x + dx) (y + dy) = 1 ∧
        1 ≤ P.sides (x + dx) (y + dy) ∧ P.sides (x + dx) (y + dy) ≤ 2) :
    (∑ p ∈ P.cells 3, (1 - e p.1 p.2)) ≤ ∑ p ∈ P.low, e p.1 p.2 := by
  calc
    _ = #((P.cells 3).filter fun p => e p.1 p.2 = 0) := by
      rw [card_filter]
      apply sum_congr rfl
      intro p _
      split <;> omega
    _ ≤ #(P.low.filter fun p => e p.1 p.2 = 1) := by
      apply card_le_card_of_injOn (fun p => (p.1 + dx, p.2 + dy))
      · rintro ⟨x, y⟩ hp
        obtain ⟨mem, missing⟩ := mem_filter.mp hp
        obtain ⟨edge, lo, hi⟩ := send x y (mem_filter.mp mem).2 missing
        refine mem_filter.mpr ⟨?_, edge⟩
        have win := P.covers (x + dx) (y + dy) (by omega)
        apply mem_union.mpr
        rcases (show P.sides (x + dx) (y + dy) = 1 ∨ P.sides (x + dx) (y + dy) = 2 by omega)
          with one | two
        · exact Or.inl (mem_filter.mpr ⟨win, one⟩)
        · exact Or.inr (mem_filter.mpr ⟨win, two⟩)
      · intro p _ q _ eq
        simpa [Prod.ext_iff] using eq
    _ = _ := by
      rw [card_filter]
      apply sum_congr rfl
      intro p _
      have := bit p.1 p.2
      split <;> omega

lemma disjoint_cells {i j : ℕ} (ne : i ≠ j) : Disjoint (P.cells i) (P.cells j) := by
  apply disjoint_left.mpr
  intro p hp hq
  exact ne ((mem_filter.mp hp).2.symm.trans (mem_filter.mp hq).2)

lemma sum_sides (i : ℕ) : (∑ p ∈ P.cells i, P.sides p.1 p.2) = P.a i * i :=
  sum_const_nat fun _ hp => (mem_filter.mp hp).2

/-- Each three-sided square sends one charge. A square with one or two sides
receives at most one charge per boundary edge. -/
lemma count_bound : P.a 3 ≤ P.a 1 + 2 * P.a 2 := by
  have bottom := P.charge P.h 0 1 P.horizontal (by
    intro x y h
    simpa using (P.middle x y h).1)
  have top := P.charge (fun x y => P.h x (y + 1)) 0 (-1)
    (fun x y => P.horizontal x (y + 1)) (by
      intro x y h
      simpa [sub_eq_add_neg] using (P.middle x y h).2.1)
  have left := P.charge P.v 1 0 P.vertical (by
    intro x y h
    simpa using (P.middle x y h).2.2.1)
  have right := P.charge (fun x y => P.v (x + 1) y) (-1) 0
    (fun x y => P.vertical (x + 1) y) (by
      intro x y h
      simpa [sub_eq_add_neg] using (P.middle x y h).2.2.2)
  have sent : (∑ p ∈ P.cells 3, ((1 - P.h p.1 p.2) + (1 - P.h p.1 (p.2 + 1)) +
      (1 - P.v p.1 p.2) + (1 - P.v (p.1 + 1) p.2))) = P.a 3 := by
    rw [show P.a 3 = (P.cells 3).card * 1 by simp [a]]
    apply sum_const_nat
    rintro ⟨x, y⟩ hp
    have h : P.sides x y = 3 := (mem_filter.mp hp).2
    have := P.side_bounds x y
    unfold Boundary.sides at h
    dsimp
    omega
  have received : (∑ p ∈ P.low, P.sides p.1 p.2) = P.a 1 + 2 * P.a 2 := by
    rw [low, sum_union (P.disjoint_cells (by decide)), P.sum_sides, P.sum_sides, mul_one, mul_comm]
  rw [← sent, ← received]
  simp only [Boundary.sides, sum_add_distrib]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add bottom top) left) right

end Polygon

lemma half_works : Works (1 / 2) := by
  intro P
  have strict : P.a 3 < 2 * (P.a 1 + P.a 2) := by
    have := P.count_bound
    have := P.one_pos
    omega
  have h : (P.a 3 : ℝ) < ↑(2 * (P.a 1 + P.a 2)) := Nat.cast_lt.mpr strict
  push_cast at h
  linarith

/-! ### A row of teeth of alternating width -/

namespace Comb

/-- There are n teeth. In row y each tooth has width three for even y
and width one for odd y. A solid strip in row −1 joins them. -/
def edges (n : ℤ) : Boundary where
  h x y := if 0 ≤ x ∧ x < 4 * n - 1 ∧
      (y = -1 ∨ (y = 0 ∧ x % 4 = 3) ∨
        (0 < y ∧ y < 2 * n ∧ x % 2 = 0) ∨ (y = 2 * n ∧ x % 4 = 1)) then 1 else 0
  v x y := if 0 ≤ x ∧ x < 4 * n ∧
      ((y = -1 ∧ (x = 0 ∨ x = 4 * n - 1)) ∨
        (0 ≤ y ∧ y < 2 * n ∧ (x % 4 = y % 2 ∨ x % 4 = 3 - y % 2))) then 1 else 0

variable {n : ℤ}

lemma simple (hn : 0 < n) (x y : ℤ) :
    (edges n).degree x y = 0 ∨ (edges n).degree x y = 2 := by
  simp only [Boundary.degree, edges]
  grind (splits := 25)

/-- Follow the colors along a tooth. Its two sides move one step horizontally
at each change of width. -/
structure Coloring (n : ℤ) where
  f : ℤ → ℤ → Bool
  hori : ∀ x y, (edges n).h x y = 1 → f x y = f (x + 1) y
  vert : ∀ x y, (edges n).v x y = 1 → f x y = f x (y + 1)

namespace Coloring

variable (C : Coloring n) {i x y : ℤ}

lemma across (hx : 0 ≤ x) (hw : x + 1 < 4 * n) (even : x % 2 = 0)
    (hy : 0 < y) (ht : y < 2 * n) {u v : ℤ}
    (hu : x ≤ u ∧ u ≤ x + 1) (hv : x ≤ v ∧ v ≤ x + 1) : C.f u y = C.f v y := by
  have link := C.hori x y (by simp [edges]; omega)
  have : u = x ∨ u = x + 1 := by omega
  have : v = x ∨ v = x + 1 := by omega
  grind

lemma up (hi : 0 ≤ i) (hn : i < n) (hy : 0 ≤ y) (ht : y < 2 * n) :
    C.f (4 * i + y % 2) y = C.f (4 * i) 0 ∧
    C.f (4 * i + 3 - y % 2) y = C.f (4 * i + 3) 0 := by
  induction y, hy using Int.leInduction with
  | base => simp
  | succ y hy ih =>
    obtain ⟨left, right⟩ := ih (by omega)
    have L := C.vert (4 * i + y % 2) y (by simp [edges]; omega)
    have R := C.vert (4 * i + 3 - y % 2) y (by simp [edges]; omega)
    rw [L] at left
    rw [R] at right
    constructor
    · refine Eq.trans ?_ left
      apply C.across (x := 4 * i) <;> omega
    · refine Eq.trans ?_ right
      apply C.across (x := 4 * i + 2) <;> omega

/-- The horizontal edge across the top joins the two sides of one tooth. -/
lemma tooth (hi : 0 ≤ i) (hn : i < n) : C.f (4 * i) 0 = C.f (4 * i + 3) 0 := by
  have top := C.hori (4 * i + 1) (2 * n) (by simp [edges]; omega)
  obtain ⟨left, right⟩ := C.up hi hn (y := 2 * n - 1) (by omega) (by omega)
  rw [show (2 * n - 1) % 2 = 1 by omega] at left right
  rw [show 4 * i + 3 - 1 = 4 * i + 1 + 1 by omega] at right
  have L := C.vert (4 * i + 1) (2 * n - 1) (by simp [edges]; omega)
  have R := C.vert (4 * i + 1 + 1) (2 * n - 1) (by simp [edges]; omega)
  rw [sub_add_cancel] at L R
  exact left.symm.trans (L.trans (top.trans (R.symm.trans right)))

/-- The gaps between consecutive teeth join their endpoints along row zero. -/
lemma base (hi : 0 ≤ i) (hn : i < n) : C.f (4 * i) 0 = C.f 0 0 := by
  induction i, hi using Int.leInduction with
  | base => simp
  | succ i hi ih =>
    have gap := C.hori (4 * i + 3) 0 (by simp [edges]; omega)
    rw [show 4 * (i + 1) = 4 * i + 3 + 1 by omega, ← gap, ← C.tooth hi (by omega)]
    exact ih (by omega)

lemma bottom (hn : 0 < n) (hx : 0 ≤ x) (hw : x < 4 * n) :
    C.f x (-1) = C.f 0 0 := by
  induction x, hx using Int.leInduction with
  | base => simpa using C.vert 0 (-1) (by simp [edges]; omega)
  | succ x hx ih =>
    rw [← C.hori x (-1) (by simp [edges]; omega)]
    exact ih (by omega)

lemma along_side (hx : 0 ≤ x) (hw : x < 4 * n) (hy : 0 ≤ y) (ht : y < 2 * n)
    (side : x % 4 = y % 2 ∨ x % 4 = 3 - y % 2) : C.f x y = C.f 0 0 := by
  let i := x / 4
  have hi : 0 ≤ i := by unfold i; omega
  have hn : i < n := by unfold i; omega
  obtain ⟨left, right⟩ := C.up hi hn hy ht
  rcases side with l | r
  · rw [show x = 4 * i + y % 2 by unfold i; omega, left, C.base hi hn]
  · rw [show x = 4 * i + 3 - y % 2 by unfold i; omega, right, ← C.tooth hi hn, C.base hi hn]

end Coloring

lemma connected (hn : 0 < n) : (edges n).Connected := by
  intro f hori vert
  let C : Coloring n := ⟨f, hori, vert⟩
  refine ⟨f 0 0, ?_⟩
  intro x y edge
  simp only [edges] at edge
  have hx : 0 ≤ x := by grind
  have hw : x < 4 * n := by grind
  by_cases bottom : y = -1
  · exact bottom.symm ▸ C.bottom hn hx hw
  by_cases up : (edges n).v x y = 1
  · simp [edges] at up
    exact C.along_side hx hw (by omega) (by omega) (by omega)
  · have down : 0 < y ∧ (edges n).v x (y - 1) = 1 := by
      simp [edges] at up ⊢
      grind
    have eq := vert x (y - 1) down.2
    rw [sub_add_cancel] at eq
    simp [edges] at down
    exact eq.symm.trans (C.along_side hx hw (by omega) (by omega) (by omega))

def window (n : ℤ) : Finset (ℤ × ℤ) :=
  Icc (-1) (4 * n - 1) ×ˢ Icc (-2) (2 * n)

lemma covers (n x y : ℤ) (h : (edges n).sides x y ≠ 0) : (x, y) ∈ window n := by
  by_contra out
  simp only [window, mem_product, mem_Icc] at out
  apply h
  simp [Boundary.sides, edges]
  omega

/-- Use n + 1 teeth so that we can count n complete blocks away from the ends. -/
def polygon (n : ℕ) : Polygon where
  toBoundary := edges (n + 1)
  horizontal := by intros; simp only [edges]; split <;> decide
  vertical := by intros; simp only [edges]; split <;> decide
  simple := simple (by omega)
  connected := connected (by omega)
  nonempty := by
    refine ⟨0, -1, ?_⟩
    have bottom : (edges (n + 1)).h 0 (-1) = 1 := by simp [edges]; omega
    unfold Boundary.sides
    omega
  window := window (n + 1)
  covers := covers (n + 1)

/-- Away from the ends, the columns with even x have both horizontal edges
and exactly one vertical edge. -/
lemma three (n : ℕ) (i y : ℤ) (hi : 0 ≤ i) (hw : i < 2 * n)
    (hy : 1 ≤ y) (ht : y ≤ 2 * n) : (2 * i, y) ∈ (polygon n).cells 3 := by
  apply mem_filter.mpr
  constructor
  · simp only [polygon, window, mem_product, mem_Icc]
    omega
  · simp only [polygon, Boundary.sides, edges]
    grind (splits := 20)

/-- In each block of four columns, one of the two odd columns has no
boundary edge. It alternates between the tooth and the gap. -/
lemma zero (n : ℕ) (i y : ℤ) (hi : 0 ≤ i) (hw : i < n)
    (hy : 1 ≤ y) (ht : y ≤ 2 * n) :
    (4 * i + 1 + 2 * (y % 2), y) ∈ (polygon n).cells 0 := by
  apply mem_filter.mpr
  constructor
  · simp only [polygon, window, mem_product, mem_Icc]
    omega
  · simp [polygon, Boundary.sides, edges]
    omega

/-- A rectangular index set for the columns selected in each of 2n rows. -/
def indices (m n : ℕ) := Ico (0 : ℤ) m ×ˢ Icc (1 : ℤ) (2 * n)

lemma card_indices (m n : ℕ) : #(indices m n) = m * (2 * n) := by
  rw [indices, card_product, Int.card_Ico, Int.card_Icc]
  apply congrArg₂ (· * ·) <;> omega

lemma many_three (n : ℕ) : 4 * n ^ 2 ≤ (polygon n).a 3 := by
  rw [show 4 * n ^ 2 = #(indices (2 * n) n) by rw [card_indices]; ring]
  apply card_le_card_of_injOn (fun p => (2 * p.1, p.2))
  · rintro ⟨i, y⟩ hp
    simp only [indices, mem_coe, mem_product, mem_Ico, mem_Icc] at hp
    exact three n i y hp.1.1 (by omega) hp.2.1 hp.2.2
  · rintro ⟨i, y⟩ _ ⟨j, z⟩ _ eq
    simp only [Prod.mk.injEq] at eq ⊢
    omega

lemma many_zero (n : ℕ) : 2 * n ^ 2 ≤ (polygon n).a 0 := by
  rw [show 2 * n ^ 2 = #(indices n n) by rw [card_indices]; ring]
  apply card_le_card_of_injOn (fun p => (4 * p.1 + 1 + 2 * (p.2 % 2), p.2))
  · rintro ⟨i, y⟩ hp
    simp only [indices, mem_coe, mem_product, mem_Ico, mem_Icc] at hp
    exact zero n i y hp.1.1 hp.1.2 hp.2.1 hp.2.2
  · rintro ⟨i, y⟩ _ ⟨j, z⟩ _ eq
    simp only [Prod.mk.injEq] at eq ⊢
    omega

lemma card_window (n : ℕ) : #(polygon n).window = (4 * n + 5) * (2 * n + 5) := by
  simp only [polygon, window, card_product, Int.card_Icc]
  apply congrArg₂ (· * ·) <;> omega

/-- Leave all the end effects in the error term by counting the rest of the window. -/
lemma few_low (n : ℕ) : (polygon n).a 1 + (polygon n).a 2 ≤ 2 * n ^ 2 + 30 * n + 25 := by
  let P := polygon n
  have dis : Disjoint (P.cells 0 ∪ P.cells 3) (P.cells 1 ∪ P.cells 2) := by
    rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> apply P.disjoint_cells <;> decide
  have sub : (P.cells 0 ∪ P.cells 3) ∪ (P.cells 1 ∪ P.cells 2) ⊆ P.window :=
    union_subset (union_subset (filter_subset _ _) (filter_subset _ _))
      (union_subset (filter_subset _ _) (filter_subset _ _))
  have count := card_le_card sub
  rw [card_union_of_disjoint dis, card_union_of_disjoint (P.disjoint_cells (by decide)),
    card_union_of_disjoint (P.disjoint_cells (by decide)), card_window] at count
  change P.a 0 + P.a 3 + (P.a 1 + P.a 2) ≤ _ at count
  nlinarith only [count, many_zero n, many_three n]

end Comb

/-- For any larger constant the quadratic term eventually dominates the ends. -/
lemma sharp {k : ℝ} (hk : Works k) : k ≤ 1 / 2 := by
  by_contra! gt
  have pos : 0 < 4 * k - 2 := by linarith
  obtain ⟨n, big⟩ := exists_nat_gt (55 / (4 * k - 2))
  have large := (div_lt_iff₀ pos).mp big
  have hn : 0 < n := by
    by_contra! h
    rw [Nat.le_zero.mp h, Nat.cast_zero] at large
    linarith
  have one : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have small : ((Comb.polygon n).a 1 : ℝ) + (Comb.polygon n).a 2 ≤
      2 * (n : ℝ) ^ 2 + 30 * n + 25 := by exact_mod_cast Comb.few_low n
  have many : 4 * (n : ℝ) ^ 2 ≤ (Comb.polygon n).a 3 := by exact_mod_cast Comb.many_three n
  have ratio := (mul_le_mul_of_nonneg_left many (show 0 ≤ k by linarith)).trans_lt
    (hk (Comb.polygon n))
  nlinarith only [one, small, ratio, mul_lt_mul_of_pos_left large (by linarith : (0 : ℝ) < n)]

public theorem solution : IsGreatest {k : ℝ | Works k} (1 / 2) :=
  ⟨half_works, fun _ hk => sharp hk⟩

end Bariz.Turkey.TST2025.P5
