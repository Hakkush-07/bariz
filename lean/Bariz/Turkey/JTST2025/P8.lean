module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Rotate
public import Mathlib.Order.Bounds.Defs

import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.List.Nodup

/-!
# Turkey JBMO Team Selection Test 2025, Problem 8

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3566388p34801668) ·
[Author's solution](https://hakan-karakus.com/problems#2025-turkiye-jbmo-tst-p8)

## Restatement

Mark $1024$ points on a circle and label them with distinct real numbers. For an unmarked
point $Q$ on the circle, a marked point $P$ is $Q$-good if its label is the largest
on at least one of the two arcs from $Q$ to $P$. The score of $Q$ is the number of
$Q$-good points. Find the greatest $k$ such that every labeling admits a $Q$ with
score at least $k$.

## Solution

**Answer.** $k=11$.

First, we prove that every configuration admits a point $Q$ with score at least $11$.
Let $a_i$ be the label at $P_i$, where $a_1>a_2>\cdots>a_{1024}$. For every unmarked
$Q$, both $P_1$ and $P_2$ are $Q$-good. Of the two arcs $P_1P_2$, choose one whose
interior contains at least $511$ marked points, and let $a_{i_3}$ be the greatest
number in the interior of that arc. Then $P_{i_3}$ is $Q$-good for every $Q$ on the
chosen arc. Next, among the two subarcs from $P_{i_3}$ to $P_1$ and $P_2$, choose one
whose interior contains at least $255$ marked points. Let $a_{i_4}$ be the greatest
number in the interior of this subarc. Then $P_{i_4}$ is $Q$-good for every $Q$ on it.
Continue in this way.

More precisely, put $i_1=1$ and $i_2=2$. At step $k=3$ the chosen arc contains
at least $2^{12-k}-1$ marked points in its interior. Splitting such an arc at its
greatest interior label leaves at least $(2^{12-k}-2)/2=2^{11-k}-1$ interior points
on one side. We can therefore choose $P_{i_k}$ all the way up to $k=11$.
Any unmarked point $Q$ in the final arc then has $P_{i_1},P_{i_2},\ldots,P_{i_{11}}$ as
$Q$-good points, so its score is at least $11$.

It remains to construct a configuration in which no point has score greater than $11$.
Place the marked points at the vertices of a regular $1024$-gon. Write $1023$ and
$1024$ at two diametrically opposite vertices, then write $1022$ and $1021$ at the
midpoints of the two resulting arcs. At each subsequent step, for $k=2,3,\ldots,9$,
place the remaining $2^k$ largest numbers at the midpoints of the arcs determined by
the $2^k$ points placed so far.

At each stage, only the new point in the arc containing $Q$ can be $Q$-good. Indeed,
to reach any other new point in either direction we must first pass an old point,
whose label is larger. Thus each of these nine stages increases the score by exactly
$1$. After all numbers have been placed, every point has score at most $11$. Hence the
required maximum is $11$. $\square$

## Formalization

Only the circular order matters. Start just after $Q$ and read the labels clockwise.
A point is good exactly when its label sets a new record reading from either end.
Moving $Q$ within a gap leaves this list unchanged. Moving to the next gap rotates it.

Cut the circle at its largest label. It contributes one point for every $Q$.
The remaining labels form an open arc. From a chosen gap, scan outward in both
directions and count records until reaching the ends of the arc.

Split a nonempty arc at its largest label $m$. For a gap on either side, $m$
counts once and prevents any label on the far side from setting a record.
Thus the score is one plus the score in the subarc containing the gap.

An arc with at least $2^d-1$ labels has a gap scoring at least $d$. For $d=0$
this is immediate. With at least $2^{d+1}-1$ labels, the larger subarc has at
least $2^d-1$ labels. Choose a gap there by induction and count $m$ as well.

For equality, build an arc of $2^d-1$ labels with every gap scoring $d$.
Start with the empty arc. To pass from $d$ to $d+1$, put two such arcs on either
side of a new maximum, using disjoint intervals of real labels for the two arcs.
Every gap gains exactly one point. For example, with seven labels one can use
$1,3,2,7,4,6,5$.

Restoring the largest label on the circle adds one to every score. Since
$1024=2^{10}$, the answer is $11$.
-/

namespace Bariz.Turkey.JTST2025.P8

/-- List the marks clockwise starting just after $Q$. The two arcs from $Q$
to $x$ contain the labels before and after $x$, respectively. -/
@[expose] public def Good (order : List ℝ) (x : ℝ) : Prop :=
  ∃ l r, order = l ++ x :: r ∧ ((∀ y ∈ l, y < x) ∨ ∀ y ∈ r, y < x)

open Classical in
/-- Distinct labels identify the points, so a point good on both arcs counts once. -/
@[expose] public noncomputable def score (order : List ℝ) : ℕ :=
  (order.toFinset.filter (Good order)).card

/-- Moving $Q$ through the gaps gives exactly the rotations of the circular list. -/
@[expose] public def Guaranteed (n k : ℕ) : Prop :=
  ∀ points : List ℝ, points.length = n → points.Nodup →
    ∃ order, points ~r order ∧ k ≤ score order

variable {xs l r u v : List ℝ} {x m : ℝ} {d : ℕ}

/-! ### Counting records from the two ends -/

open Classical in
/-- The labels which are larger than everything to their right. -/
noncomputable def records (xs : List ℝ) : Finset ℝ :=
  xs.toFinset.filter fun x => ∃ l r, xs = l ++ x :: r ∧ ∀ y ∈ r, y < x

lemma mem_records : x ∈ records xs ↔ ∃ l r, xs = l ++ x :: r ∧ ∀ y ∈ r, y < x := by
  classical
  rw [records, Finset.mem_filter, List.mem_toFinset, and_iff_right_iff_imp]
  rintro ⟨l, r, eq, _⟩
  exact List.mem_iff_append.mpr ⟨l, r, eq⟩

lemma mem_records_cons :
    x ∈ records (m :: xs) ↔ (x = m ∧ ∀ y ∈ xs, y < m) ∨ x ∈ records xs := by
  rw [mem_records, mem_records]
  constructor
  · rintro ⟨l, r, eq, hr⟩
    rcases List.cons_eq_append_iff.mp eq with ⟨_, h⟩ | ⟨t, _, h⟩
    · obtain ⟨rfl, rfl⟩ := List.cons.inj h
      exact Or.inl ⟨rfl, hr⟩
    · exact Or.inr ⟨t, r, h, hr⟩
  · rintro (⟨rfl, h⟩ | ⟨l, r, rfl, hr⟩)
    · exact ⟨[], xs, rfl, h⟩
    · exact ⟨m :: l, r, rfl, hr⟩

lemma good_iff : Good xs x ↔ x ∈ records xs ∪ records xs.reverse := by
  rw [Finset.mem_union, mem_records, mem_records]
  constructor
  · rintro ⟨l, r, rfl, hl | hr⟩
    · exact Or.inr ⟨r.reverse, l.reverse, by simp, by simpa using hl⟩
    · exact Or.inl ⟨l, r, rfl, hr⟩
  · rintro (⟨l, r, rfl, hr⟩ | ⟨l, r, eq, hr⟩)
    · exact ⟨l, r, rfl, Or.inr hr⟩
    · have h := congrArg List.reverse eq
      exact ⟨r.reverse, l.reverse, by simpa using h, Or.inl (by simpa using hr)⟩

lemma score_eq (xs : List ℝ) : score xs = (records xs ∪ records xs.reverse).card := by
  classical
  unfold score
  congr 1
  ext x
  rw [Finset.mem_filter, List.mem_toFinset, ← good_iff, and_iff_right_iff_imp]
  rintro ⟨l, r, eq, _⟩
  exact List.mem_iff_append.mpr ⟨l, r, eq⟩

def Below (m : ℝ) (xs : List ℝ) : Prop := ∀ x ∈ xs, x < m

@[simp] lemma below_append : Below m (l ++ r) ↔ Below m l ∧ Below m r := by
  simp [Below, or_imp, forall_and]

@[simp] lemma below_reverse : Below m xs.reverse ↔ Below m xs := by simp [Below]

lemma Below.not_record (h : Below m xs) : m ∉ records xs := by
  intro hm
  obtain ⟨l, r, eq, _⟩ := mem_records.mp hm
  exact (lt_irrefl m) (h m (List.mem_iff_append.mpr ⟨l, r, eq⟩))

/-- A maximum hides everything beyond it when scanning from the right. -/
lemma records_peak (hl : Below m l) (hr : Below m r) :
    records (l ++ m :: r) = insert m (records r) := by
  induction l with
  | nil =>
    ext x
    rw [List.nil_append, mem_records_cons, Finset.mem_insert]
    exact or_congr (and_iff_left hr) Iff.rfl
  | cons a l ih =>
    have ha := hl a List.mem_cons_self
    have tail : Below m l := fun y hy => hl y (List.mem_cons_of_mem a hy)
    have blocked : ¬ ∀ y ∈ l ++ m :: r, y < a :=
      fun h => ha.not_gt (h m (by simp))
    ext x
    rw [List.cons_append, mem_records_cons, ih tail]
    exact or_iff_right fun h => blocked h.2

lemma reverse_records_peak (hl : Below m l) (hr : Below m r) :
    records (l ++ m :: r).reverse = insert m (records l.reverse) := by
  simpa using records_peak (below_reverse.mpr hr) (below_reverse.mpr hl)

/-- Cut an open arc into $l$ and $r$ at a gap and count records outward
from that gap, stopping at the ends of the arc. -/
noncomputable def gapScore (l r : List ℝ) : ℕ :=
  (records l ∪ records r.reverse).card

lemma add_peak (hl : Below m l) (hr : Below m r) :
    (insert m (records l ∪ records r.reverse)).card = gapScore l r + 1 := by
  apply Finset.card_insert_of_notMem
  rw [Finset.mem_union, not_or]
  exact ⟨hl.not_record, (below_reverse.mpr hr).not_record⟩

/-- Cut the circle at the largest label $m$. It contributes exactly one point. -/
lemma circle_score (hl : Below m l) (hr : Below m r) :
    score (r ++ m :: l) = gapScore l r + 1 := by
  rw [score_eq, records_peak hr hl, reverse_records_peak hr hl, Finset.insert_union,
    Finset.union_insert, Finset.insert_idem, add_peak hl hr]

/-- For a gap to the left of $m$, keep only the left subarc and count $m$. -/
lemma gap_left (hl : Below m (u ++ v)) (hr : Below m r) :
    gapScore u (v ++ m :: r) = gapScore u v + 1 := by
  obtain ⟨hu, hv⟩ := below_append.mp hl
  rw [gapScore, reverse_records_peak hv hr, Finset.union_insert, add_peak hu hv]

/-- The same rule for a gap to the right of $m$. -/
lemma gap_right (hl : Below m l) (hr : Below m (u ++ v)) :
    gapScore (l ++ m :: u) v = gapScore u v + 1 := by
  obtain ⟨hu, hv⟩ := below_append.mp hr
  rw [gapScore, records_peak hl hu, Finset.insert_union, add_peak hu hv]

/-! ### A gap with a large score -/

lemma split_max (ne : xs ≠ []) (nd : xs.Nodup) :
    ∃ l m r, xs = l ++ m :: r ∧ Below m l ∧ Below m r := by
  let m := xs.max ne
  obtain ⟨l, r, eq⟩ := List.mem_iff_append.mp (List.max_mem ne)
  refine ⟨l, m, r, eq, below_append.mp ?_⟩
  have hm : m ∉ l ++ r := by
    rw [eq, List.nodup_middle, List.nodup_cons] at nd
    exact nd.1
  intro x hx
  have mem : x ∈ xs := by
    rw [eq]
    exact (List.mem_append.mp hx).elim (List.mem_append_left _)
      (fun h => List.mem_append_right _ (List.mem_cons_of_mem _ h))
  exact lt_of_le_of_ne (List.le_max_of_mem mem) (ne_of_mem_of_not_mem hx hm)

/-- An arc with at least $2^d-1$ marks has a gap of score at least $d$.
Keep the larger of the subarcs on either side of the maximum. -/
lemma long_arc (nd : xs.Nodup) (len : 2 ^ d ≤ xs.length + 1) :
    ∃ u v, xs = u ++ v ∧ d ≤ gapScore u v := by
  induction d generalizing xs with
  | zero => exact ⟨[], xs, rfl, Nat.zero_le _⟩
  | succ d ih =>
    rw [pow_succ] at len
    have ne : xs ≠ [] := by
      intro h
      rw [h, List.length_nil] at len
      have := Nat.two_pow_pos d
      omega
    obtain ⟨l, m, r, rfl, hl, hr⟩ := split_max ne nd
    rw [List.length_append, List.length_cons] at len
    rw [List.nodup_middle, List.nodup_cons] at nd
    rcases le_total r.length l.length with h | h
    · obtain ⟨u, v, rfl, bound⟩ := ih nd.2.of_append_left (by omega)
      refine ⟨u, v ++ m :: r, List.append_assoc _ _ _, ?_⟩
      rw [gap_left hl hr]
      exact Nat.succ_le_succ bound
    · obtain ⟨u, v, rfl, bound⟩ := ih nd.2.of_append_right (by omega)
      refine ⟨l ++ m :: u, v, by simp, ?_⟩
      rw [gap_right hl hr]
      exact Nat.succ_le_succ bound

/-! ### An arrangement with the same score at every gap -/

def Uniform (d : ℕ) (xs : List ℝ) : Prop :=
  ∀ u v, xs = u ++ v → gapScore u v = d

/-- Every gap lies in one subarc, including the two gaps adjacent to $m$. -/
lemma split_gap (h : l ++ m :: r = u ++ v) :
    (∃ w, l = u ++ w ∧ v = w ++ m :: r) ∨ (∃ w, u = l ++ m :: w ∧ r = w ++ v) := by
  rcases List.append_eq_append_iff.mp h with ⟨t, rfl, ht⟩ | left
  · rcases List.cons_eq_append_iff.mp ht with ⟨rfl, rfl⟩ | ⟨w, rfl, rfl⟩
    · exact Or.inl ⟨[], by simp, rfl⟩
    · exact Or.inr ⟨w, rfl, rfl⟩
  · exact Or.inl left

lemma Uniform.join (left : Uniform d l) (right : Uniform d r) (hl : Below m l) (hr : Below m r) :
    Uniform (d + 1) (l ++ m :: r) := by
  intro u v cuts
  rcases split_gap cuts with ⟨w, rfl, rfl⟩ | ⟨w, rfl, rfl⟩
  · rw [gap_left hl hr, left u w rfl]
  · rw [gap_right hl hr, right w v rfl]

/-- Use disjoint intervals of labels for the two halves, with the largest
label in the middle. This keeps all labels distinct at every stage. -/
lemma balanced_arc (d : ℕ) (a b : ℝ) (hab : a < b) :
    ∃ xs : List ℝ, xs.length + 1 = 2 ^ d ∧ xs.Nodup ∧
      (∀ x ∈ xs, a < x ∧ x < b) ∧ Uniform d xs := by
  induction d generalizing a b with
  | zero =>
    refine ⟨[], rfl, List.nodup_nil, by simp, ?_⟩
    intro u v h
    obtain ⟨rfl, rfl⟩ := List.nil_eq_append_iff.mp h
    simp [gapScore, records]
  | succ d ih =>
    obtain ⟨m, am, mb⟩ := exists_between hab
    obtain ⟨t, at', tm⟩ := exists_between am
    obtain ⟨l, lenL, ndL, inL, left⟩ := ih a t at'
    obtain ⟨r, lenR, ndR, inR, right⟩ := ih t m tm
    have hl : Below m l := fun x hx => (inL x hx).2.trans tm
    have hr : Below m r := fun x hx => (inR x hx).2
    refine ⟨l ++ m :: r, ?_, ?_, ?_, left.join right hl hr⟩
    · rw [List.length_append, List.length_cons, pow_succ]
      omega
    · rw [List.nodup_middle, List.nodup_cons, List.nodup_append]
      refine ⟨fun h => (lt_irrefl m) (below_append.mpr ⟨hl, hr⟩ m h), ndL, ndR, ?_⟩
      intro x hx y hy
      exact ((inL x hx).2.trans (inR y hy).1).ne
    · intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact ⟨(inL x h).1, (hl x h).trans mb⟩
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨am, mb⟩
      · exact ⟨at'.trans (inR x h).1, (hr x h).trans mb⟩

/-! ### Returning to the circle -/

/-- With $m$ first, each rotation is a cut in the remaining list. -/
lemma rotation_gap (rot : m :: xs ~r l) :
    ∃ u v, xs = u ++ v ∧ l = v ++ m :: u := by
  obtain ⟨n, hn, rfl⟩ := List.isRotated_iff_mod.mp rot
  rw [List.rotate_eq_drop_append_take hn]
  cases n with
  | zero => exact ⟨xs, [], by simp, by simp⟩
  | succ n => exact ⟨xs.take n, xs.drop n, (List.take_append_drop n xs).symm, rfl⟩

lemma lower_bound (d : ℕ) : Guaranteed (2 ^ d) (d + 1) := by
  intro xs len nd
  have ne : xs ≠ [] := by
    intro eq
    rw [eq, List.length_nil] at len
    exact (Nat.two_pow_pos d).ne len
  obtain ⟨l, m, r, rfl, hl, hr⟩ := split_max ne nd
  have rot : l ++ m :: r ~r m :: (r ++ l) := List.isRotated_append (l := l) (l' := m :: r)
  have below : Below m (r ++ l) := below_append.mpr ⟨hr, hl⟩
  have size := rot.perm.length_eq
  rw [len, List.length_cons] at size
  obtain ⟨u, v, cut, h⟩ := long_arc (List.nodup_cons.mp (rot.nodup_iff.mp nd)).2 size.le
  rw [cut] at rot below
  obtain ⟨hu, hv⟩ := below_append.mp below
  refine ⟨v ++ m :: u, rot.trans (List.isRotated_append (l := m :: u) (l' := v)), ?_⟩
  rw [circle_score hu hv]
  exact Nat.succ_le_succ h

lemma balanced_circle (d : ℕ) :
    ∃ points : List ℝ, points.length = 2 ^ d ∧ points.Nodup ∧
      ∀ order, points ~r order → score order = d + 1 := by
  obtain ⟨xs, len, nd, bounds, uniform⟩ := balanced_arc d 0 1 zero_lt_one
  have below : Below 1 xs := fun x hx => (bounds x hx).2
  refine ⟨1 :: xs, len, List.nodup_cons.mpr ⟨?_, nd⟩, ?_⟩
  · exact fun h => (lt_irrefl _) (below 1 h)
  · intro order rot
    obtain ⟨u, v, rfl, rfl⟩ := rotation_gap rot
    obtain ⟨hu, hv⟩ := below_append.mp below
    rw [circle_score hu hv, uniform u v rfl]

/-- For $2^d$ marked points the best guaranteed score is $d+1$. -/
public theorem power_of_two (d : ℕ) : IsGreatest {k : ℕ | Guaranteed (2 ^ d) k} (d + 1) := by
  refine ⟨lower_bound d, ?_⟩
  intro k hk
  obtain ⟨points, len, nd, all⟩ := balanced_circle d
  obtain ⟨order, rot, le⟩ := hk points len nd
  exact le.trans_eq (all order rot)

public theorem solution : IsGreatest {k : ℕ | Guaranteed 1024 k} 11 :=
  power_of_two 10

end Bariz.Turkey.JTST2025.P8
