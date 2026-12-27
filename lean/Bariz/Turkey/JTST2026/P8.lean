module

public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Finset.Lattice.Union
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Turkey JBMO Team Selection Test 2026, Problem 8

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3822397p37946478)

Initially $n\ge 1$ points are marked on a board, no three collinear. Aslı
joins each pair by a segment, in an order of her choice, marking the segment.
She scores a point if the two endpoints have been joined to an even and an
odd number of points, in either order, just before her move. Find her maximum
score. The playable vertices are the original $n$ points throughout.

## Solution

**Answer.** The maximum score is
$$
\begin{cases}
0 & \text{if } n=1,\\
n(n-2)/2 & \text{if } n \text{ is even},\\
\binom{n}{2}-2 & \text{if } n\ge3 \text{ is odd}.
\end{cases}
$$

We join each pair of the original $n$ points exactly once. Call a vertex odd or even
according to its current degree. A scoring move
transfers odd status from one endpoint to the other. A miss creates or
removes two odd vertices. We minimize the number of misses.

First consider two odd vertices $x,y$ and a set of even vertices. For each
pair $a,b$ in the set, play
$$
xa,\quad yb,\quad ay,\quad bx.
$$
All four moves score and restore the original parities. If one vertex $a$
is left over, play $xa,xy,ay$. Again all three moves score and restore the
parities. This processes all links from $x,y$ to the set, using $xy$ itself
exactly when the set has odd size.

**Case 1.** Suppose $n$ is even. All $n$ vertices must finish odd, so at least $n/2$
moves miss.
Start with $xy$, use the four-move blocks for the remaining vertices, then
play recursively on those vertices. This loses just one point per pair,
giving $n(n-2)/2$ points.

**Case 2.** Suppose $n\ge3$ is odd. The first and last moves miss because all degrees
start and finish even. Start with $xy$. While at least three other vertices
remain, take two of them $a,b$ and play $xa,yb$. Now $a,b$ are odd.
Use the procedure above from $a,b$ to the other vertices excluding $x,y$.
Their number is odd, so this uses $ab$ too. Play $ay,bx$ to transfer odd
status back to $x,y$. Every edge incident to $a$ or $b$ is now used, so
remove them and repeat. With one vertex $a$ left beside $x,y$, play $xa,ay$.
Only the last of these two moves misses. The score is $\binom n2-2$.

For $n=1$ there are no moves and the score is zero. $\square$
-/

open Finset

namespace Bariz.Turkey.JTST2026.P8

public abbrev Vertices := Finset ℕ
public abbrev Graph := ℕ → Vertices

@[expose] public def edge (x y i : ℕ) : Vertices :=
  if i = x then {y} else if i = y then {x} else ∅

@[expose] public def complete (v : Vertices) (i : ℕ) : Vertices :=
  if i ∈ v then v.erase i else ∅

/-- A play records its edges, the odd-degree vertices before and after, and the
number of missed points. In a scoring move the odd status passes from x to y.
Two plays can be concatenated precisely when their edge sets are disjoint
and the intermediate odd-degree sets agree. -/
public inductive Play : Graph → Vertices → Vertices → ℕ → Prop
  | idle (s) : Play (fun _ => ∅) s s 0
  | start {x y s} (ne : x ≠ y) (hx : x ∉ s) (hy : y ∉ s) :
      Play (edge x y) s (insert x (insert y s)) 1
  | score {x y s} (ne : x ≠ y) (hx : x ∉ s) (hy : y ∉ s) :
      Play (edge x y) (insert x s) (insert y s) 0
  | finish {x y s} (ne : x ≠ y) (hx : x ∉ s) (hy : y ∉ s) :
      Play (edge x y) (insert x (insert y s)) s 1
  | append {g h s t u k l} (p : Play g s t k) (q : Play h t u l)
      (fresh : ∀ i, Disjoint (g i) (h i)) :
      Play (fun i => g i ∪ h i) s u (k + l)

/-- Every pair of the n original points is joined exactly once. -/
@[expose] public def Scores (n : ℕ) : Set ℕ :=
  {r | ∃ t k, Play (complete (range n)) ∅ t k ∧ r = n.choose 2 - k}

variable {s t u v : Vertices} {g h : Graph} {k l x y a b : ℕ}

lemma Play.parity (p : Play g s t k) (i : ℕ) :
    ((if i ∈ s then 1 else 0) + #(g i)) % 2 = if i ∈ t then 1 else 0 := by
  induction p with
  | idle => simp only [card_empty, add_zero]; split <;> decide
  | start | score | finish =>
    simp only [edge, mem_insert]
    split_ifs <;> simp_all
  | append _ _ fresh left right =>
    rw [card_union_of_disjoint (fresh i)]
    omega

/-- Only a missed point can increase the number of odd degrees. -/
lemma Play.odd_bound (p : Play g s t k) :
    #t ≤ #s + 2 * k ∧ #t % 4 = (#s + 2 * k) % 4 := by
  induction p with
  | idle => simp
  | start ne hx hy | finish ne hx hy =>
    rw [card_insert_of_notMem (by simp [ne, hx]), card_insert_of_notMem hy]
    omega
  | score _ hx hy => rw [card_insert_of_notMem hx, card_insert_of_notMem hy]; omega
  | append => omega

/-- From the empty board even the first move costs a point. -/
lemma Play.no_free_start (p : Play g s t k) (start : s = ∅) (free : k = 0) :
    t = ∅ ∧ ∀ i, g i = ∅ := by
  induction p with
  | idle => exact ⟨start, fun _ => rfl⟩
  | score | finish => simp at start
  | start => contradiction
  | append _ _ _ left right =>
    obtain ⟨mid, h⟩ := left start (by omega)
    obtain ⟨last, e⟩ := right mid (by omega)
    exact ⟨last, fun i => by simp [h, e]⟩

lemma complete_end (p : Play (complete v) ∅ t k) :
    t = if Even #v then v else ∅ := by
  ext i
  have eq := p.parity i
  by_cases hi : i ∈ v
  · have := card_pos.mpr ⟨i, hi⟩
    simp only [complete, hi, ↓reduceIte, notMem_empty, zero_add, card_erase_of_mem hi] at eq
    split
    · rename_i even
      rw [Nat.even_iff] at even
      exact iff_of_true (by split at eq <;> first | assumption | omega) hi
    · rename_i odd
      rw [Nat.even_iff] at odd
      exact iff_of_false (by intro h; rw [ite_eq_left h] at eq; omega) (notMem_empty _)
  · simp [complete, hi] at eq
    split <;> simp_all

lemma odd_lower (p : Play (complete v) ∅ t k) (odd : ¬ Even #v) (size : 3 ≤ #v) :
    2 ≤ k := by
  have last := complete_end p
  rw [ite_eq_right odd] at last
  have moves := p.odd_bound
  rw [last, card_empty] at moves
  have nonzero : k ≠ 0 := by
    intro zero
    obtain ⟨i, hi⟩ := card_pos.mp (by omega : 0 < #v)
    have h := (p.no_free_start rfl zero).2 i
    rw [complete, ite_eq_left hi] at h
    have c := card_erase_of_mem hi
    rw [h, card_empty] at c
    omega
  omega

/-- Edges between two new vertices and all vertices of v. -/
def links (x y : ℕ) (v : Vertices) (i : ℕ) : Vertices :=
  (if i = x ∨ i = y then v else ∅) ∪ (if i ∈ v then {x, y} else ∅)

lemma mem_links {i j : ℕ} : j ∈ links x y v i ↔
    ((i = x ∨ i = y) ∧ j ∈ v) ∨ (i ∈ v ∧ (j = x ∨ j = y)) := by
  simp only [links, mem_union]
  split_ifs <;> simp_all

lemma mem_edge {i j : ℕ} : j ∈ edge x y i ↔ i = x ∧ j = y ∨ i = y ∧ j = x := by
  unfold edge
  split_ifs <;> simp_all

lemma mem_complete {i j : ℕ} : j ∈ complete v i ↔ i ∈ v ∧ j ∈ v ∧ i ≠ j := by
  unfold complete
  split_ifs <;> simp_all
  grind

/-- Concatenate two plays on a specified partition of the edges. -/
lemma combine {e : Graph} {r : ℕ} (p : Play g s t k) (q : Play h t u l)
    (count : k + l = r) (cover : ∀ i j, j ∈ e i ↔ j ∈ g i ∨ j ∈ h i)
    (disj : ∀ i j, j ∈ g i → j ∈ h i → False) : Play e s u r := by
  have eq : e = fun i => g i ∪ h i :=
    funext fun i => Finset.ext fun j => (cover i j).trans mem_union.symm
  rw [eq, ← count]
  exact p.append q (fun i => disjoint_left.mpr (fun {_} => disj i _))

/-- Extra odd vertices untouched by the play keep their status. -/
lemma Play.frame (p : Play g s t k) (v : Vertices) (out : ∀ i ∈ v, g i = ∅) :
    Play g (s ∪ v) (t ∪ v) k := by
  induction p with
  | idle => exact .idle _
  | @start x y s ne hx hy | @score x y s ne hx hy | @finish x y s ne hx hy =>
    have xv : x ∉ v := fun h => by simpa [edge] using out x h
    have yv : y ∉ v := fun h => by simpa [edge, ne.symm] using out y h
    simp only [insert_union]
    first
    | exact .start ne (by simp [hx, xv]) (by simp [hy, yv])
    | exact .score ne (by simp [hx, xv]) (by simp [hy, yv])
    | exact .finish ne (by simp [hx, xv]) (by simp [hy, yv])
  | append _ _ fresh left right =>
    simp only [union_eq_empty] at out
    exact (left fun i hi => (out i hi).1).append (right fun i hi => (out i hi).2) fresh

/-- Transfer the two odd degrees from x,y to a,b along xa and yb. -/
lemma transfer (xy : x ≠ y) (ab : a ≠ b) (xa : x ≠ a) (xb : x ≠ b) (ya : y ≠ a) (yb : y ≠ b) :
    Play (fun i => edge x a i ∪ edge y b i) {x,y} {a,b} 0 := by
  have p : Play (edge x a) {x,y} {a,y} 0 :=
    .score xa (by simp [xy]) (by simp [ya.symm])
  have q : Play (edge y b) {a,y} {a,b} 0 := by
    rw [pair_comm a y, pair_comm a b]
    exact .score yb (by simp [ya]) (by simp [ab.symm])
  exact p.append q (by
    intro i
    rw [disjoint_left]
    simp only [mem_edge]
    grind)

/-- Transfer to a,b, play on the remaining vertices, then transfer back
along the other two edges. Taking an empty middle play gives a four-cycle. -/
lemma rectangle (xy : x ≠ y) (ab : a ≠ b) (xa : x ≠ a) (xb : x ≠ b)
    (ya : y ≠ a) (yb : y ≠ b) (middle : Play g {a,b} {a,b} 0)
    (out : ∀ i j, j ∈ g i → i ≠ x ∧ i ≠ y ∧ j ≠ x ∧ j ≠ y) :
    Play (fun i => links x y {a,b} i ∪ g i) {x,y} {x,y} 0 := by
  have p := transfer xy ab xa xb ya yb
  have q := transfer ab xy.symm ya.symm xa.symm yb.symm xb.symm
  rw [pair_comm y x] at q
  have first := p.append middle (by
    intro i
    rw [disjoint_left]
    intro j hj hg
    have := out i j hg
    simp only [mem_union, mem_edge] at hj
    grind)
  apply combine first q rfl
  · intro i j
    simp only [mem_union, mem_edge, mem_links, mem_insert, mem_singleton]
    grind
  · intro i j hij hji
    simp only [mem_union, mem_edge] at hij hji
    grind

/-- With x,y odd and a even, xa, xy, ya score and restore the same state. -/
lemma triangle (xy : x ≠ y) (xa : x ≠ a) (ya : y ≠ a) :
    Play (fun i => links x y {a} i ∪ edge x y i) {x,y} {x,y} 0 := by
  have u : Play (edge x a) {x,y} {a,y} 0 :=
    .score xa (by simp [xy]) (by simp [ya.symm])
  have v : Play (edge y x) {a,y} {a,x} 0 := by
    rw [pair_comm a y, pair_comm a x]
    exact .score xy.symm (by simp [ya]) (by simp [xa])
  have w : Play (edge a y) {a,x} {x,y} 0 := by
    rw [pair_comm x y]
    exact .score ya.symm (by simp [xa.symm]) (by simp [xy.symm])
  have first := u.append v (by
    intro i
    rw [disjoint_left]
    simp only [mem_edge]
    grind)
  apply combine first w rfl
  · intro i j
    simp only [mem_union, mem_edge, mem_links, mem_singleton]
    grind
  · intro i j
    simp only [mem_union, mem_edge]
    grind

lemma pairs_induction {P : Vertices → Prop} (empty : P ∅) (one : ∀ a, P {a})
    (step : ∀ a b v, a ≠ b → a ∉ v → b ∉ v → P v → P (insert a (insert b v)))
    (v : Vertices) : P v := by
  suffices P v ∧ ∀ a ∉ v, P (insert a v) from this.1
  induction v using Finset.induction_on with
  | empty => exact ⟨empty, fun a _ => one a⟩
  | @insert b v hb ih =>
    refine ⟨ih.2 b hb, fun a ha => ?_⟩
    simp only [mem_insert, not_or] at ha
    exact step a b v ha.1 ha.2 hb ih.1

/-- Process all edges from the two odd vertices to v, in blocks of four.
If one vertex is left over, use the triangle and include xy as well. -/
lemma all_links (xy : x ≠ y) (hx : x ∉ v) (hy : y ∉ v) :
    Play (fun i => links x y v i ∪ (if Even #v then ∅ else edge x y i)) {x,y} {x,y} 0 := by
  induction v using pairs_induction with
  | empty =>
    have eq : links x y ∅ = fun _ => ∅ := by ext; simp [mem_links]
    simp only [card_empty, Even.zero, ↓reduceIte, eq, union_empty]
    exact .idle _
  | one a =>
    simp only [card_singleton, Nat.not_even_one, ↓reduceIte]
    exact triangle xy (by simpa using hx) (by simpa using hy)
  | step a b v ab ha hb ih =>
    simp only [mem_insert, not_or] at hx hy
    have block := rectangle xy ab hx.1 hx.2.1 hy.1 hy.2.1 (.idle {a,b}) (by simp)
    simp only [union_empty] at block
    have par : Even #(insert a (insert b v)) ↔ Even #v := by
      rw [card_insert_of_notMem (by simp [ab, ha]), card_insert_of_notMem hb,
        Nat.even_iff, Nat.even_iff]
      omega
    simp only [par]
    apply combine block (ih hx.2.2 hy.2.2) rfl
    · intro i j
      simp only [mem_union, mem_links, mem_insert, mem_singleton]
      grind
    · intro i j
      split <;> simp only [mem_union, mem_links, mem_insert, mem_singleton, mem_edge, notMem_empty]
      all_goals grind

/-- For even n, draw one new edge, score on every link to the other vertices,
then play recursively there while the two new vertices stay odd. -/
lemma even_play (ev : Even #v) : Play (complete v) ∅ v (#v / 2) := by
  induction v using pairs_induction with
  | empty =>
    rw [show complete ∅ = fun _ => ∅ by ext; simp [mem_complete]]
    exact .idle _
  | one a => simp at ev
  | step x y v xy hx hy ih =>
    rw [card_insert_of_notMem (by simp [xy, hx]), card_insert_of_notMem hy] at ev ⊢
    have even : Even #v := by rw [Nat.even_iff] at ev ⊢; omega
    have start : Play (edge x y) ∅ {x,y} 1 := .start xy (by simp) (by simp)
    have cross := all_links xy hx hy
    simp only [even, ↓reduceIte, union_empty] at cross
    have first := start.append cross (by
      intro i
      rw [disjoint_left]
      simp only [mem_edge, mem_links]
      grind)
    have rest := (ih even).frame {x,y} (by
      intro i hi
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl <;> simp [complete, *])
    rw [empty_union, union_comm, insert_union, singleton_union] at rest
    apply combine first rest (by omega)
    · intro i j
      simp only [mem_union, mem_complete, mem_edge, mem_links, mem_insert]
      grind
    · intro i j
      simp only [mem_union, mem_complete, mem_edge, mem_links]
      grind

/-- Suppose xy was the opening move. For each pair a,b in the remaining
odd-sized set, transfer the odd degrees to a,b, process their links and
their mutual edge, then transfer back. Only the final move misses. -/
lemma odd_tail (xy : x ≠ y) (hx : x ∉ v) (hy : y ∉ v) (odd : ¬ Even #v) :
    Play (fun i => links x y v i ∪ complete v i) {x,y} ∅ 1 := by
  induction v using pairs_induction with
  | empty => simp at odd
  | one a =>
    have xa : x ≠ a := by simpa using hx
    have ya : y ≠ a := by simpa using hy
    have p : Play (edge x a) {x,y} {a,y} 0 :=
      .score xa (by simp [xy]) (by simp [ya.symm])
    have q : Play (edge a y) {a,y} ∅ 1 := .finish (s := ∅) ya.symm (by simp) (by simp)
    apply combine p q rfl
    · intro i j
      simp only [mem_union, mem_links, mem_complete, mem_edge, mem_singleton]
      grind
    · intro i j
      simp only [mem_edge]
      grind
  | step a b v ab ha hb ih =>
    simp only [mem_insert, not_or] at hx hy
    rw [card_insert_of_notMem (by simp [ab, ha]), card_insert_of_notMem hb] at odd
    have ov : ¬ Even #v := by rw [Nat.even_iff] at odd ⊢; omega
    have middle := all_links ab ha hb
    simp only [ov, ↓reduceIte] at middle
    have block := rectangle xy ab hx.1 hx.2.1 hy.1 hy.2.1 middle (by
      intro i j
      simp only [mem_union, mem_links, mem_edge]
      grind)
    apply combine block (ih hx.2.2 hy.2.2 ov) rfl
    · intro i j
      simp only [mem_union, mem_links, mem_complete, mem_edge, mem_insert, mem_singleton]
      grind
    · intro i j
      simp only [mem_union, mem_links, mem_complete, mem_edge, mem_insert, mem_singleton]
      grind

lemma odd_play (odd : ¬ Even #v) (size : 3 ≤ #v) : Play (complete v) ∅ ∅ 2 := by
  induction v using pairs_induction with
  | empty => simp at size
  | one a => simp at size
  | step x y v xy hx hy _ =>
    rw [card_insert_of_notMem (by simp [xy, hx]), card_insert_of_notMem hy] at odd
    have ov : ¬ Even #v := by rw [Nat.even_iff] at odd ⊢; omega
    have start : Play (edge x y) ∅ {x,y} 1 := .start xy (by simp) (by simp)
    apply combine start (odd_tail xy hx hy ov) rfl
    · intro i j
      simp only [mem_union, mem_links, mem_complete, mem_edge, mem_insert]
      grind
    · intro i j
      simp only [mem_union, mem_links, mem_complete, mem_edge]
      grind

lemma even_score {n : ℕ} (pos : 0 < n) (ev : Even n) :
    n.choose 2 - n / 2 = n * (n - 2) / 2 := by
  rw [Nat.choose_two_right]
  have hi : 2 ≤ n := by rw [Nat.even_iff] at ev; omega
  have eq : n * (n - 1) = n * (n - 2) + n := by
    conv => lhs; rw [show n - 1 = n - 2 + 1 by omega, mul_add, mul_one]
  rw [Nat.even_iff] at ev
  omega

public theorem solution (n : ℕ) (hn : 0 < n) :
    IsGreatest (Scores n)
      (if Even n then n * (n - 2) / 2 else if n = 1 then 0 else n * (n - 1) / 2 - 2) := by
  split
  · rename_i ev
    rw [← even_score hn ev]
    have play := even_play (v := range n) (by simpa using ev)
    rw [card_range] at play
    refine ⟨⟨_, _, play, rfl⟩, ?_⟩
    rintro _ ⟨t, k, p, rfl⟩
    have bound := p.odd_bound.1
    rw [complete_end p, card_range, ite_eq_left ev, card_range, card_empty] at bound
    omega
  · rename_i odd
    split
    · subst n
      have no_edges : complete (range 1) = fun _ => ∅ := by
        funext i
        apply Finset.eq_empty_of_forall_notMem
        intro j hj
        simp only [mem_complete, mem_range] at hj
        omega
      constructor
      · exact ⟨∅, 0, by rw [no_edges]; exact Play.idle _, rfl⟩
      · rintro _ ⟨t, k, _, rfl⟩
        simp
    · rename_i ne
      have size : 3 ≤ #(range n) := by rw [card_range]; rw [Nat.even_iff] at odd; omega
      have ov : ¬ Even #(range n) := by simpa using odd
      rw [← Nat.choose_two_right]
      refine ⟨⟨_, _, odd_play ov size, rfl⟩, ?_⟩
      rintro _ ⟨t, k, p, rfl⟩
      exact Nat.sub_le_sub_left (odd_lower p ov size) _

end Bariz.Turkey.JTST2026.P8
