module

public import Mathlib.Data.Fintype.Fin
public import Mathlib.Order.Bounds.Defs
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2014, Problem 9

[Problem on AoPS](https://artofproblemsolving.com/community/c6h580322p3426175)

## Restatement

On a $2014\times2014$ board, green worms start in the bottom left square and
brown worms in the top left square. A green worm can move one square right or up,
and a brown worm one square right or down. What is the least total number of worms
needed to visit every square at least once?

## Solution

**Answer.** $1343$.

Number rows from the top and columns from the left, starting at zero.
Send $672$ green worms and $671$ brown worms as follows.

* Green worm $i$, for $0\le i\le671$, climbs to row $1342+i$ in the first
column. It goes right to column $671+i$, climbs to row $i$, then goes right
to the last column.
* Brown worm $i$, for $0\le i\le670$, goes right to column $i$, descends
to row $1341-i$, goes right to column $1343+i$, then descends to the bottom.

In column $671+i$ the green worms with smaller indices cover the rows above
the climb of worm $i$ and those with larger indices cover the rows below. This
covers the middle $672$ columns. To the left the green worms cover the bottom
$672$ rows and to the right they cover the top $672$ rows. In column $i$ on
the left, brown worm $i$ and its predecessors cover rows $0$ through $1341$.
In column $1343+i$ on the right, worm $i$ and its successors cover rows $671$
through $2013$.

For the bound let $g,b$ be the numbers of green and brown worms on an
$n\times n$ board. We may assume $g+b\le n$ and extend every route to its
opposite corner. We will show that the green squares can be covered by
$g$ disjoint staircases. This lets us count crossings even when several
worms go through the same square.

At the vertical grid line $x$ let $A(x,y)$ be the number of green worms
crossing in rows strictly above $y$. At the outer boundaries use their
starting and finishing rows. Thus $A$ is nondecreasing in both coordinates,
and a green visit to square $(x,y)$ gives $A(x+1,y+1)>A(x,y)$.

Put $r=0$ on the top and left boundaries. At all other grid points put
$$
r(x,y)=\min\{r(x-1,y-1)+1,\ \max\{A(x,y),g+x-n\}\}.
$$
In other words we allow the count to rise by at most one per diagonal step.
It is nondecreasing in both coordinates by induction. At a green visit both
entries in the minimum for $r(x+1,y+1)$ exceed $r(x,y)$, so the count rises
by one there. The term $g+x-n$ ensures that the count finishes high enough.
Indeed the recurrence gives, by induction,
$$
\min\{g+x-n,y\}\le r(x,y)\le\min\{x,y,g\},
$$
so $r(n,y)=\min\{g,y\}$.

For each $1\le q\le g$, mark the squares with $r(x,y)<q\le r(x+1,y+1)$.
They form a staircase from the bottom row to row $q-1$ in the last column.
To see this, let $h(x)$ be the first row index with $r(x,h(x)+1)\ge q$,
or $n$ if none exists. In column $x$ the marked rows run from $h(x+1)$
through $\min\{h(x),n-1\}$. The staircases are disjoint, since each rise
is at most one. The $q$th starts no earlier than column $q-1$, so it contains
at most $2(n-q)+1$ squares. In all there are at most $2ng-g^2$ green marks.

Reflect the procedure vertically for the brown worms. We get at most
$2nb-b^2$ brown marks. Every green staircase meets every brown one. Indeed,
at the first column where both are present the newly starting one comes
from its own side of the board. At the last column their finishing rows
are in the opposite order since $g+b\le n$. They cannot switch order without
meeting. Within each colour the staircases are disjoint, so these $gb$
intersections count distinct squares.

Consequently, putting $k=g+b$, we have
$$
n^2\le 2nk-g^2-b^2-gb,\qquad
(2n-3k)(2n-k)+(g-b)^2\le0.
$$
Hence $3k\ge2n$, which gives $k\ge1343$ for $n=2014$. $\square$

## Formalization

A route records the row at each vertical grid line, counted from the side
where the worm finishes. To count intersections, Lean sums a local inequality
for the two counts around each square. The interior edges cancel and the
right boundary contributes the term $gb$.
-/

namespace Bariz.Turkey.TST2014.P9

open Finset

/-- Heights at the vertical grid lines, measured in rows from the destination side. -/
@[expose] public def Route (n : ℕ) (h : ℕ → ℕ) : Prop :=
  h 0 = n - 1 ∧ h n = 0 ∧ ∀ x < n, h (x + 1) ≤ h x

variable {g b n : ℕ}

@[expose] public def Visit (G : Fin g → ℕ → ℕ) (x y : ℕ) : Prop :=
  ∃ i, G i (x + 1) ≤ y ∧ y ≤ G i x

@[expose] public def Cover (n k : ℕ) : Prop :=
  ∃ (g b : ℕ) (G : Fin g → ℕ → ℕ) (B : Fin b → ℕ → ℕ),
    k = g + b ∧ (∀ i, Route n (G i)) ∧ (∀ i, Route n (B i)) ∧
      ∀ x < n, ∀ y < n, Visit G x y ∨ Visit B x (n - 1 - y)

section Counting

variable {G : Fin g → ℕ → ℕ}

private def above (G : Fin g → ℕ → ℕ) (x y : ℕ) :=
  univ.filter (fun i => G i x < y)

private lemma more (routes : ∀ i, Route n (G i)) {x y : ℕ} (hx : x < n)
    (hit : Visit G x y) : (above G x y).card < (above G (x + 1) (y + 1)).card := by
  obtain ⟨i, a, b⟩ := hit
  apply card_lt_card
  have sub : above G x y ⊆ above G (x + 1) (y + 1) := by
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _, (lt_of_le_of_lt ((routes j).2.2 x hx)
      (mem_filter.mp hj).2).trans (Nat.lt_succ_self y)⟩
  exact (ssubset_iff_of_subset sub).mpr
    ⟨i, mem_filter.mpr ⟨mem_univ _, by omega⟩, fun h => (mem_filter.mp h).2.not_ge b⟩

/-- On each diagonal, spread out jumps of the count into unit steps. -/
private def target (n : ℕ) (G : Fin g → ℕ → ℕ) (x y : ℕ) :=
  max (g + x - n) (above G x y).card

private def rank (n : ℕ) (G : Fin g → ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _ + 1, 0 => 0
  | x + 1, y + 1 => min (rank n G x y + 1) (target n G (x + 1) (y + 1))

private lemma capped (x y : ℕ) : rank n G x y ≤ target n G x y := by
  cases x <;> cases y <;> simp [rank]

private lemma bounds (hg : g ≤ n) (x y : ℕ) (hx : x ≤ n) :
    min (g + x - n) y ≤ rank n G x y ∧ rank n G x y ≤ min g (min x y) := by
  induction x generalizing y with
  | zero => simp [rank, Nat.sub_eq_zero_of_le hg]
  | succ x ih =>
    cases y with
    | zero => simp [rank]
    | succ y =>
      have := ih y (by omega)
      have size : (above G (x + 1) (y + 1)).card ≤ g := by
        simpa using (card_le_univ (above G (x + 1) (y + 1)))
      rw [rank, target]
      omega

private lemma along (routes : ∀ i, Route n (G i)) (x y : ℕ) (hx : x < n) :
    rank n G x y ≤ rank n G (x + 1) y := by
  induction x generalizing y with
  | zero => simp [rank]
  | succ x ih =>
    cases y with
    | zero => simp [rank]
    | succ y =>
      have step : above G (x + 1) (y + 1) ⊆ above G (x + 2) (y + 1) := by
        intro i hi
        exact mem_filter.mpr ⟨mem_univ _,
          lt_of_le_of_lt ((routes i).2.2 _ hx) (mem_filter.mp hi).2⟩
      conv_lhs => rw [rank, target]
      conv_rhs => rw [rank, target]
      exact min_le_min (Nat.add_le_add_right (ih y (by omega)) 1)
        (max_le_max (by omega) (card_le_card step))

private lemma down (x y : ℕ) : rank n G x y ≤ rank n G x (y + 1) := by
  induction x generalizing y with
  | zero => simp [rank]
  | succ x ih =>
    cases y with
    | zero => simp [rank]
    | succ y =>
      have step : above G (x + 1) (y + 1) ⊆ above G (x + 1) (y + 2) :=
        fun _ hi => mem_filter.mpr ⟨mem_univ _, Nat.lt_succ_of_lt (mem_filter.mp hi).2⟩
      conv_lhs => rw [rank, target]
      conv_rhs => rw [rank, target]
      exact min_le_min (Nat.add_le_add_right (ih y) 1) (max_le_max le_rfl (card_le_card step))

private lemma rise (routes : ∀ i, Route n (G i)) {x y : ℕ} (hx : x < n)
    (hit : Visit G x y) : rank n G x y < rank n G (x + 1) (y + 1) := by
  have := more routes hx hit
  have bound := capped (n := n) (G := G) x y
  unfold target at bound
  rw [rank, target]
  omega

private abbrev Grid := ℕ → ℕ → ℤ

private def green (n : ℕ) (G : Fin g → ℕ → ℕ) : Grid := fun x y => rank n G x y
private def brown (n : ℕ) (B : Fin b → ℕ → ℕ) : Grid := fun x y => rank n B x (n - y)

private def H (r s : Grid) : Grid := fun x y =>
  r (x + 1) y - s (x + 1) y - r x y * (s (x + 1) y - s x y)

private def V (r s : Grid) : Grid := fun x y =>
  r x y + s x (y + 1) - r x y * (s x y - s x (y + 1))

/-- A unit rise on at least one diagonal pays for one square, even if both rise. -/
private lemma square {a c d e f h j k : ℤ}
    (r₃ : c ≤ e) (r₄ : d ≤ e)
    (s₁ : j ≤ k) (s₂ : k ≤ h)
    (rstep : e ≤ a + 1) (sstep : h ≤ j + 1) (hit : a < e ∨ j < h) :
    1 ≤ (e - k - d * (k - j) - (c - h - a * (h - f))) +
      (c + k - c * (h - k) - (a + j - a * (f - j))) := by
  have pay : 1 ≤ e - a + (h - j) - (e - a) * (h - j) := by
    rcases hit with h₁ | h₂
    · rw [show e - a = 1 by omega]
      linarith
    · rw [show h - j = 1 by omega]
      linarith
  linarith [mul_nonneg (sub_nonneg.mpr r₄) (sub_nonneg.mpr s₁),
    mul_nonneg (sub_nonneg.mpr r₃) (sub_nonneg.mpr s₂)]

private lemma cell {B : Fin b → ℕ → ℕ} (rg : ∀ i, Route n (G i)) (rb : ∀ i, Route n (B i))
    {x y : ℕ} (hx : x < n) (hy : y < n) (hit : Visit G x y ∨ Visit B x (n - 1 - y)) :
    let r := green n G
    let s := brown n B
    1 ≤ (H r s x (y + 1) - H r s x y) + (V r s (x + 1) y - V r s x y) := by
  have step {m : ℕ} (W : Fin m → ℕ → ℕ) (i : ℕ) :
      rank n W (x + 1) (i + 1) ≤ rank n W x i + 1 := by
    rw [rank]
    exact min_le_left _ _
  let z := n - 1 - y
  dsimp [H, V, green, brown]
  rw [show n - (y + 1) = z by omega, show n - y = z + 1 by omega]
  apply square
  · exact_mod_cast down (n := n) (G := G) (x + 1) y
  · exact_mod_cast along rg x (y + 1) hx
  · exact_mod_cast along rb x z hx
  · exact_mod_cast down (n := n) (G := B) (x + 1) z
  · exact_mod_cast step G y
  · exact_mod_cast step B z
  · rcases hit with h | h
    · exact .inl (by exact_mod_cast rise rg hx h)
    · exact .inr (by exact_mod_cast rise rb hx h)

end Counting

private lemma telescope (h v : Grid)
    (localBound : ∀ x < n, ∀ y < n,
      1 ≤ (h x (y + 1) - h x y) + (v (x + 1) y - v x y)) :
    (n : ℤ) ^ 2 ≤ (∑ x ∈ range n, (h x n - h x 0)) + ∑ y ∈ range n, (v n y - v 0 y) := by
  calc
    _ = ∑ _x ∈ range n, ∑ _y ∈ range n, (1 : ℤ) := by simp [sq]
    _ ≤ ∑ x ∈ range n, ∑ y ∈ range n,
        ((h x (y + 1) - h x y) + (v (x + 1) y - v x y)) :=
      sum_le_sum fun x hx => sum_le_sum fun y hy =>
        localBound x (mem_range.mp hx) y (mem_range.mp hy)
    _ = _ := by
      simp_rw [sum_add_distrib, sum_range_sub]
      congr 1
      rw [sum_comm]
      exact sum_congr rfl fun y _ => sum_range_sub (fun x => v x y) n

private def cap (k i : ℕ) : ℤ := ↑(min k i)

private lemma caps (hn : g ≤ n) :
    (∑ i ∈ range n, cap g (i + 1)) + (∑ i ∈ range n, cap g i) =
      2 * n * (g : ℤ) - (g : ℤ) ^ 2 := by
  rw [← sum_add_distrib]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [sum_range_add]
  have first : ∑ i ∈ range g, (cap g (i + 1) + cap g i) = (g : ℤ) ^ 2 := by
    calc
      _ = ∑ i ∈ range g, (((↑(i + 1) : ℤ) ^ 2) - (i : ℤ) ^ 2) := by
        refine sum_congr rfl fun i hi => ?_
        rw [mem_range] at hi
        unfold cap
        rw [min_eq_right hi, min_eq_right hi.le]
        push_cast
        ring
      _ = _ := by
        refine (sum_range_sub (fun i => (i : ℤ) ^ 2) g).trans ?_
        simp [sq]
  rw [first]
  have suffix (i : ℕ) : cap g (g + i + 1) + cap g (g + i) = ↑g + (g : ℤ) := by
    unfold cap
    rw [min_eq_left (show g ≤ g + i + 1 by omega), min_eq_left (Nat.le_add_right g i)]
  simp_rw [suffix]
  rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add]
  ring

section Boundary

variable {G : Fin g → ℕ → ℕ} {B : Fin b → ℕ → ℕ}

private lemma horizontal (hg : g ≤ n) (hb : b ≤ n) (x : ℕ) (hx : x < n) :
    H (green n G) (brown n B) x n - H (green n G) (brown n B) x 0 ≤
      cap g (x + 1) + cap b (x + 1) := by
  have edge {k : ℕ} (W : Fin k → ℕ → ℕ) (i : ℕ) : rank n W i 0 = 0 := by
    cases i <;> simp [rank]
  dsimp [H, green, brown, cap]
  simp only [Nat.sub_self, edge, Nat.cast_zero, zero_sub, sub_zero, sub_neg_eq_add,
    mul_zero, zero_mul]
  have := (bounds (G := G) hg (x + 1) n hx).2
  have := (bounds (G := B) hb (x + 1) n hx).2
  omega

private lemma boundary (G : Fin g → ℕ → ℕ) (hg : g ≤ n) (j : ℕ) :
    rank n G n j = min g j := by
  have := bounds (G := G) hg n j le_rfl
  omega

private lemma vertical (h : g + b ≤ n) (y : ℕ) :
    V (green n G) (brown n B) n y - V (green n G) (brown n B) 0 y =
      cap g y + cap b (n - 1 - y) - g * (cap b (n - y) - cap b (n - (y + 1))) := by
  dsimp [V, green, brown]
  simp only [rank, Nat.cast_zero, zero_add, zero_mul, sub_zero,
    boundary G (by omega : g ≤ n), boundary B (by omega : b ≤ n)]
  rw [show n - (y + 1) = n - 1 - y by omega]
  unfold cap
  by_cases e : g ≤ y
  · rw [min_eq_left e]
  · rw [min_eq_left (show b ≤ n - 1 - y by omega), min_eq_left (show b ≤ n - y by omega)]
    simp

end Boundary

private lemma cost {G : Fin g → ℕ → ℕ} {B : Fin b → ℕ → ℕ}
    (rg : ∀ i, Route n (G i)) (rb : ∀ i, Route n (B i))
    (hits : ∀ x < n, ∀ y < n, Visit G x y ∨ Visit B x (n - 1 - y)) (hn : g + b ≤ n) :
    (n : ℤ) ^ 2 ≤ 2 * n * (g : ℤ) - (g : ℤ) ^ 2 +
      (2 * n * (b : ℤ) - (b : ℤ) ^ 2) - (g : ℤ) * b := by
  let r := green n G
  let s := brown n B
  have hg : g ≤ n := by omega
  have hb : b ≤ n := by omega
  have total := telescope (n := n) (H r s) (V r s)
    (fun x hx y hy => cell rg rb hx hy (hits x hx y hy))
  have top : ∑ x ∈ range n, (H r s x n - H r s x 0) ≤
      (∑ x ∈ range n, cap g (x + 1)) + ∑ x ∈ range n, cap b (x + 1) := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun x hx => horizontal hg hb x (mem_range.mp hx)
  have side : ∑ y ∈ range n, (V r s n y - V r s 0 y) =
      (∑ y ∈ range n, cap g y) + (∑ y ∈ range n, cap b y) - (g : ℤ) * b := by
    change ∑ y ∈ range n, (V (green n G) (brown n B) n y -
      V (green n G) (brown n B) 0 y) = _
    simp_rw [vertical hn]
    rw [sum_sub_distrib, sum_add_distrib, sum_range_reflect (cap b),
      ← mul_sum, sum_range_sub' (fun y => cap b (n - y))]
    simp [cap, hb]
  linarith only [total, top, side, caps hg, caps hb]

private lemma lower {k : ℕ} (h : Cover n k) : 2 * n ≤ 3 * k := by
  obtain ⟨g, b, G, B, rfl, rg, rb, hits⟩ := h
  by_contra! small
  have bound := cost rg rb hits (by omega)
  have a : 0 < (2 : ℤ) * n - 3 * (g + (b : ℤ)) := by omega
  have c : 0 < (2 : ℤ) * n - (g + (b : ℤ)) := by omega
  nlinarith only [bound, mul_pos a c, sq_nonneg ((g : ℤ) - b)]

section Construction

private def up (n g b i x : ℕ) : ℕ :=
  if x = 0 then n - 1 else if x ≤ b + i then n - g + i else if x < n then i else 0

private def fall (n g b i x : ℕ) : ℕ :=
  if x ≤ i then n - 1 else if x ≤ n - b + i then g + i else 0

private lemma greenHit {x y i : ℕ} (fit : g + b ≤ n) (hx : x < n) (hi : i < g)
    (low : i ≤ y) (high : y ≤ n - g + i)
    (before : x < b + i → n - g + i = y) (after : b + i < x → i = y) :
    Visit (fun j : Fin g => up n g b j.val) x y := by
  refine ⟨⟨i, hi⟩, ?_⟩
  dsimp [up]
  split_ifs <;> omega

private lemma brownHit {x z i : ℕ} (hi : i < b) (hz : z < n)
    (inside : i ≤ x) (outside : x ≤ n - b + i)
    (before : i < x → z ≤ g + i) (after : x < n - b + i → g + i ≤ z) :
    Visit (fun j : Fin b => fall n g b j.val) x z := by
  refine ⟨⟨i, hi⟩, ?_⟩
  dsimp [fall]
  split_ifs <;> omega

private lemma construct (fit : g + b ≤ n) (width : n ≤ g + 2 * b) (height : n ≤ 2 * g + b)
    (hb : 2 * b ≤ n) : Cover n (g + b) := by
  refine ⟨g, b, fun i => up n g b i.val, fun i => fall n g b i.val, rfl, ?_, ?_, ?_⟩
  · intro i
    refine ⟨rfl, ?_, ?_⟩
    · dsimp [up]
      split_ifs <;> omega
    · intro x hx
      dsimp [up]
      split_ifs <;> omega
  · intro i
    refine ⟨by simp [fall], ?_, ?_⟩
    · dsimp [fall]
      split_ifs <;> omega
    · intro x hx
      dsimp [fall]
      split_ifs <;> omega
  · intro x hx y hy
    by_cases left : x < b
    · by_cases bottom : n - g ≤ y
      · left
        apply greenHit fit hx (i := y - (n - g)) <;> omega
      · right
        apply brownHit (n := n) (i := min x (n - 1 - y - g)) <;> omega
    by_cases middle : x < b + g
    · left
      apply greenHit fit hx (i := min y (max (x - b) (y - (n - g)))) <;> omega
    by_cases top : y < g
    · left
      apply greenHit fit hx (i := y) <;> omega
    · right
      apply brownHit (n := n) (i := max (x - (n - b)) (n - 1 - y - g)) <;> omega

end Construction

public theorem minimum (n : ℕ) (hn : 0 < n) :
    IsLeast {k | Cover n k} ((2 * n + 2) / 3) := by
  constructor
  · change Cover n _
    have rem : n = 3 * (n / 3) ∨ n = 3 * (n / 3) + 1 ∨ n = 3 * (n / 3) + 2 := by omega
    rw [show (2 * n + 2) / 3 = (n + 2) / 3 + (n + 1) / 3 by omega]
    apply construct <;> omega
  · intro k hk
    have := lower (n := n) (k := k) hk
    omega

public theorem solution : IsLeast {k | Cover 2014 k} 1343 := minimum 2014 (by decide)

end Bariz.Turkey.TST2014.P9
