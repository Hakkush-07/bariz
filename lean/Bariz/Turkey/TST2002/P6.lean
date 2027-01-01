module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Indicator

/-!
# Turkey Team Selection Test 2002, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h528438p3006285)

## Restatement

Let $n>1$. Every segment between two of $2n+1$ points in space, no four
coplanar, is coloured red, white or blue. A set of points is monochromatically
connected if there is a colour in which every two points of the set can be
joined by a path staying in the set. Find the largest $k$ for which every
colouring has such a set of exactly $k$ points.

## Solution

**Answer.** $n+1$.

Take a largest red connected set $S$. If it contains every point we are done.
Otherwise let $T$ be the remaining points. There are no red edges across
this partition. Fix $x\in S$. At least half of $T$ is joined to $x$ in
one colour, say blue. Call these points $U$.

Let $A$ consist of the points of $S$ joined in blue to at least one point
of $U$. Then $A\cup U$ is connected in blue, via $x$. Every edge from
$S\setminus A$ to $U$ is white. Thus we can take the larger of $A$ and
$S\setminus A$ together with $U$, getting at least half the points.
We can stop at exactly $n+1$ by starting at one point and adding adjacent
points in the chosen colour.

For sharpness distribute the points as evenly as possible among four groups.
Pair the groups in the three possible ways, using a different colour for
each pairing. Colour edges between groups by the pairing joining them,
and edges inside groups red. In any one colour a connected set meets at
most two groups. Since $2n+1$ is odd the two largest groups together have
$n+1$ points. $\square$
-/

namespace Bariz.Turkey.TST2002.P6

open Finset

public inductive Colour | red | white | blue
  deriving DecidableEq

open Colour

public abbrev Painting := ℕ → ℕ → Colour

/-- Every nontrivial cut inside S has an edge of the chosen colour. -/
public def Joined (c : Painting) (a : Colour) (S : Finset ℕ) :=
  ∀ X ⊆ S, X.Nonempty → (∃ j ∈ S, j ∉ X) → ∃ i ∈ X, ∃ j ∈ S, j ∉ X ∧ c i j = a

public def Guaranteed (n k : ℕ) :=
  ∀ c : Painting, (∀ i j, c i j = c j i) →
    ∃ a S, S ⊆ range (2 * n + 1) ∧ #S = k ∧ Joined c a S

variable {c : Painting} {a : Colour} {S T : Finset ℕ}

private lemma single (c : Painting) (a : Colour) (x : ℕ) : Joined c a {x} := by
  rintro X sub ⟨i, hi⟩ ⟨j, hj, no⟩
  exact (no (((mem_singleton.mp (sub hi)).trans (mem_singleton.mp hj).symm) ▸ hi)).elim

private lemma add (sym : ∀ i j, c i j = c j i)
    (h : Joined c a S) {i j} (hi : i ∈ S) (e : c i j = a) :
    Joined c a (insert j S) := by
  rintro X sub ⟨u, hu⟩ ⟨v, hv, out⟩
  by_cases split : (X ∩ S).Nonempty ∧ ∃ k ∈ S, k ∉ X
  · obtain ⟨k, hk, hn⟩ := split.2
    obtain ⟨p, hp, q, hq, no, edge⟩ := h _ inter_subset_right split.1
      ⟨k, hk, fun m => hn (mem_inter.mp m).1⟩
    exact ⟨p, (mem_inter.mp hp).1, q, mem_insert_of_mem hq,
      fun m => no (mem_inter.mpr ⟨m, hq⟩), edge⟩
  by_cases hit : i ∈ X
  · have eq := (mem_insert.mp hv).resolve_right fun m =>
      split ⟨⟨i, mem_inter.mpr ⟨hit, hi⟩⟩, v, m, out⟩
    exact ⟨i, hit, v, hv, out, eq.symm ▸ e⟩
  · have eq := (mem_insert.mp (sub hu)).resolve_right fun m =>
      split ⟨⟨u, mem_inter.mpr ⟨hu, m⟩⟩, i, hi, hit⟩
    exact ⟨u, hu, i, mem_insert_of_mem hi, hit, by rw [eq, sym, e]⟩

private lemma trim (sym : ∀ i j, c i j = c j i) (h : Joined c a S) (k : ℕ)
    (lt : k < #S) : ∃ X ⊆ S, #X = k + 1 ∧ Joined c a X := by
  induction k with
  | zero =>
    obtain ⟨x, hx⟩ := card_pos.mp lt
    exact ⟨{x}, singleton_subset_iff.mpr hx, card_singleton _, single c a x⟩
  | succ k ih =>
    obtain ⟨X, sub, eq, con⟩ := ih (by omega)
    have diff : ∃ y ∈ S, y ∉ X := by
      by_contra! no
      have := card_le_card (show S ⊆ X from no)
      omega
    obtain ⟨x, hx, y, hy, out, e⟩ := h X sub (card_pos.mp (by omega)) diff
    exact ⟨insert y X, insert_subset hy sub, by rw [card_insert_of_notMem out, eq],
      add sym con hx e⟩

private lemma star (sym : ∀ i j, c i j = c j i)
    {x} (hx : x ∈ S) (all : ∀ y ∈ T, c x y = a) (many : ∀ u ∈ S, ∃ y ∈ T, c u y = a) :
    Joined c a (S ∪ T) := by
  rintro X sub ⟨i, hi⟩ ⟨j, hj, out⟩
  by_contra! no
  have same (v w) (hv : v ∈ S ∪ T) (hw : w ∈ S ∪ T) (e : c v w = a) :
      v ∈ X ↔ w ∈ X :=
    ⟨fun m => by by_contra k; exact no v m w hw k e,
      fun m => by by_contra k; exact no w m v hv k ((sym w v).trans e)⟩
  have eq (v) (hv : v ∈ S ∪ T) : x ∈ X ↔ v ∈ X := by
    have edge (w) (hw : w ∈ T) := same x w (mem_union_left _ hx) (mem_union_right _ hw) (all w hw)
    rcases mem_union.mp hv with m | m
    · obtain ⟨y, hy, e⟩ := many v m
      exact (edge y hy).trans (same v y hv (mem_union_right _ hy) e).symm
    · exact edge v m
  exact out ((eq j hj).mp ((eq i (sub hi)).mpr hi))

private lemma lower (n : ℕ) : Guaranteed n (n + 1) := by
  classical
  intro c sym
  let V := range (2 * n + 1)
  let candidates := V.powerset.filter fun X => Joined c red X
  have start : {0} ∈ candidates := mem_filter.mpr ⟨mem_powerset.mpr
    (singleton_subset_iff.mpr (mem_range.mpr (by omega))), single c red 0⟩
  obtain ⟨S, hs, best⟩ := candidates.exists_max_image card ⟨_, start⟩
  obtain ⟨vs, con⟩ := mem_filter.mp hs
  have sub := mem_powerset.mp vs
  obtain ⟨x, hx⟩ := card_pos.mp ((card_singleton 0).symm.le.trans (best _ start))
  have done {U b} (u : U ⊆ V) (join : Joined c b U) (big : n < #U) :
      ∃ a X, X ⊆ V ∧ #X = n + 1 ∧ Joined c a X := by
    obtain ⟨X, inc, count, h⟩ := trim sym join n big
    exact ⟨b, X, inc.trans u, count, h⟩
  by_cases big : n < #S
  · exact done sub con big
  let T := V \ S
  have size : #T = 2 * n + 1 - #S := by
    unfold T
    rw [card_sdiff_of_subset sub]
    simp [V]
  have cross (i) (hi : i ∈ S) (j) (hj : j ∈ T) : c i j ≠ red := by
    intro e
    obtain ⟨jv, js⟩ := mem_sdiff.mp hj
    exact (card_lt_card (ssubset_insert js)).not_ge (best (insert j S)
      (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset jv sub), add sym con hi e⟩))
  let B := T.filter fun y => c x y = blue
  have pick : ∃ U ⊆ T, #T ≤ 2 * #U ∧ ∃ b w, (∀ y ∈ U, c x y = b) ∧
      ∀ i ∈ S, ∀ y ∈ U, c i y ≠ b → c i y = w := by
    have subB : B ⊆ T := filter_subset _ _
    by_cases blueBig : #T ≤ 2 * #B
    · refine ⟨B, subB, blueBig, blue, white, fun _ m => (mem_filter.mp m).2,
        fun i hi y hy no => ?_⟩
      have := cross i hi y (subB hy)
      cases h : c i y <;> first | rfl | contradiction
    · have count := card_sdiff_of_subset subB
      refine ⟨T \ B, sdiff_subset, by omega, white, blue, ?_, ?_⟩
      · intro y hy
        obtain ⟨yt, yb⟩ := mem_sdiff.mp hy
        have := cross x hx y yt
        have : c x y ≠ blue := fun m => yb (mem_filter.mpr ⟨yt, m⟩)
        cases h : c x y <;> first | rfl | contradiction
      · intro i hi y hy no
        have := cross i hi y (mem_sdiff.mp hy).1
        cases h : c i y <;> first | rfl | contradiction
  obtain ⟨U, ut, large, b, w, all, other⟩ := pick
  obtain ⟨y, hy⟩ := card_pos.mp (show 0 < #U by omega)
  let A := S.filter fun i => ∃ j ∈ U, c i j = b
  have sa : A ⊆ S := filter_subset _ _
  have enough (Z : Finset ℕ) (zs : Z ⊆ S) (z : #S ≤ 2 * #Z) :
      Z ∪ U ⊆ V ∧ n < #(Z ∪ U) := by
    have dis : Disjoint Z U :=
      disjoint_left.mpr fun i zi ui => (mem_sdiff.mp (ut ui)).2 (zs zi)
    rw [card_union_of_disjoint dis]
    exact ⟨union_subset (zs.trans sub) (ut.trans sdiff_subset), by omega⟩
  by_cases many : #S ≤ 2 * #A
  · have good := enough A sa many
    exact done good.1 (star sym (mem_filter.mpr ⟨hx, y, hy, all y hy⟩) all
      (fun _ m => (mem_filter.mp m).2)) good.2
  · have count := card_sdiff_of_subset sa
    have good := enough (S \ A) sdiff_subset (by omega)
    obtain ⟨v, hv⟩ := card_pos.mp (show 0 < #(S \ A) by omega)
    have edges (u) (hu : u ∈ S \ A) (j) (hj : j ∈ U) : c u j = w := by
      obtain ⟨us, ua⟩ := mem_sdiff.mp hu
      exact other u us j hj fun e => ua (mem_filter.mpr ⟨us, j, hj, e⟩)
    exact done good.1 (star sym hv (edges v hv) (fun _ m => ⟨y, hy, edges _ m y hy⟩)) good.2

/-- Each colour cuts the four groups into two pairs. -/
private def side : Colour → ℕ → Bool
  | red, r => decide (r < 2)
  | blue, r => decide (r % 2 = 0)
  | white, r => decide (r = 0 ∨ r = 3)

private def paint (i j : ℕ) : Colour :=
  if side red (i % 4) = side red (j % 4) then red
  else if side blue (i % 4) = side blue (j % 4) then blue
  else white

private lemma respects (i j : ℕ) :
    side (paint i j) (i % 4) = side (paint i j) (j % 4) := by
  have all : ∀ r s : Fin 4, side (paint r s) r = side (paint r s) s := by decide
  have h := all ⟨i % 4, Nat.mod_lt _ (by decide)⟩ ⟨j % 4, Nat.mod_lt _ (by decide)⟩
  simpa [paint] using h

private def weight (a : Colour) (b : Bool) (i : ℕ) : ℕ :=
  if side a (i % 4) = b then 1 else 0

private lemma four (a : Colour) (b : Bool) (i : ℕ) :
    weight a b i + weight a b (i + 1) + weight a b (i + 2) + weight a b (i + 3) = 2 := by
  have all : ∀ r : Fin 4, weight a b r + weight a b (r + 1) + weight a b (r + 2) +
      weight a b (r + 3) = 2 := by cases a <;> cases b <;> decide
  simpa [weight, Nat.mod_add_mod] using all ⟨i % 4, Nat.mod_lt _ (by decide)⟩

private lemma bound (a : Colour) (b : Bool) (n : ℕ) :
    ∑ i ∈ range (2 * n + 1), weight a b i ≤ n + 1 := by
  induction n using Nat.twoStepInduction with
  | zero => cases a <;> cases b <;> decide
  | one => cases a <;> cases b <;> decide
  | more n ih _ =>
    rw [show 2 * (n + 2) + 1 = 2 * n + 1 + 4 by omega]
    iterate 4 rw [sum_range_succ]
    have := four a b (2 * n + 1)
    simp only [Nat.add_assoc, Nat.reduceAdd] at this
    omega

public theorem solution (n : ℕ) (_hn : 1 < n) :
    Guaranteed n (n + 1) ∧ ∀ k, Guaranteed n k → k ≤ n + 1 := by
  refine ⟨lower n, ?_⟩
  intro k h
  obtain ⟨a, S, sub, size, con⟩ := h paint (by intro i j; simp [paint, eq_comm])
  rcases S.eq_empty_or_nonempty with e | ⟨x, hx⟩
  · simp [e] at size
    omega
  let b := side a (x % 4)
  let X := S.filter fun i => side a (i % 4) = b
  have all : S ⊆ X := by
    intro j hj
    by_contra out
    obtain ⟨u, hu, v, hv, no, e⟩ := con X (filter_subset _ _) ⟨x, mem_filter.mpr ⟨hx, rfl⟩⟩
      ⟨j, hj, out⟩
    subst a
    exact no (mem_filter.mpr ⟨hv, (respects u v).symm.trans (mem_filter.mp hu).2⟩)
  have inc : S ⊆ (range (2 * n + 1)).filter (fun i => side a (i % 4) = b) :=
    fun _ m => mem_filter.mpr ⟨sub m, (mem_filter.mp (all m)).2⟩
  rw [← size]
  apply (card_le_card inc).trans
  simpa [weight, ← sum_filter] using bound a b n

end Bariz.Turkey.TST2002.P6
