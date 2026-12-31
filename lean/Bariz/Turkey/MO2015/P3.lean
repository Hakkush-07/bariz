module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Turkey Mathematical Olympiad 2015, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1173777p5650326)

## Restatement

Let $n\ge 4$ be an integer. Join every pair of $n$ distinct points in the plane
by a segment. What is the greatest possible number of segments whose interiors
meet no other segment?

## Solution

**Answer.** $2n-2$.

Call such a segment clear. We first prove the upper bound by induction.
With four points we have only six segments. For $n>4$, deleting a point
incident with at most two clear segments immediately gives the result,
since every remaining clear segment stays clear.

If $X,P,Y$ are collinear in that order, no segment from $P$ along
their line is clear. Suppose $PU$ and $PV$ are clear on the same side
of $XY$, with the rays in the order $PX,PU,PV,PY$. Then $U$ is in or on
triangle $PXV$, since otherwise $PU$ crosses $XV$. Thus $U$ is closer
to $XY$ than $V$ is. But $V$ is in or on triangle $PUY$ for the same
reason, giving the reverse inequality. Hence $P$ has at most two clear
segments, one on each side.

Suppose now that no three points are collinear and every point has at least
three clear neighbours. Some point $P$ lies inside a triangle of the others.
Indeed, take three clear neighbours of any point. If these four points were
in convex position, one of the three clear segments would be a diagonal,
which is impossible.

Choose a smallest-area triangle $ABC$ containing $P$ in its interior.
It contains no further point $X$ inside, since joining $X$ to the vertices
would give a smaller triangle containing $P$. So each segment $PX$ to a
point outside the triangle crosses a side. Thus the three clear segments
from $P$ must be $PA,PB,PC$.

On deleting $P$, all three sides of $ABC$ become clear. Indeed, a segment
crossing $AB$ enters triangle $PAB$. To reach its other endpoint it must
cross $PA$ or $PB$, since $PAB$ has no other points in it. The same holds
for the other two sides.
Since $n>4$, there was at least one outside point, so at least one side
becomes clear for the first time. We lose three clear segments and gain
at least one, completing the induction.

For equality take $O=(0,0)$ and $A_i=(i,i^2+n^2+1)$ for $1\le i<n$.
The points $A_i$ lie on a strictly convex arc. For $i<j$, the line
$A_iA_j$ has positive intercept $n^2+1-ij$, so $O$ lies below every such
line. The rays $OA_i$ are in order, and whenever $i<k<j$, $A_k$ is on the
same side of $A_iA_j$ as $O$. Thus all $n-1$ spokes are clear. So are the
$n-2$ consecutive edges of the arc and the segment joining its ends.
This gives $2n-2$ clear segments. $\square$

## Formalization

The signed area test for crossing checks that each line strictly separates
the endpoints of the other segment. Any three collinear points cause overlap
for all three of their segments. We therefore exclude every edge containing
a third point on its line before testing for crossings. Each clear segment
is counted twice, once in each direction.
-/

namespace Bariz.Turkey.MO2015.P3

open Finset

public abbrev Point := ℝ × ℝ

@[expose] public def area (p a b : Point) : ℝ :=
  (a.1 - p.1) * (b.2 - p.2) - (a.2 - p.2) * (b.1 - p.1)

@[expose] public def Cross (a b x y : Point) : Prop :=
  area a b x * area a b y < 0 ∧ area x y a * area x y b < 0

@[expose] public def Good (S : Finset Point) (a b : Point) : Prop :=
  a ≠ b ∧ (∀ x ∈ S, x ≠ a → x ≠ b → area a b x ≠ 0) ∧
    ∀ x ∈ S, ∀ y ∈ S, ¬Cross a b x y

open Classical in
@[expose] public noncomputable def arcs (S : Finset Point) : Finset (Point × Point) :=
  (S ×ˢ S).filter fun q => Good S q.1 q.2

variable {S : Finset Point} {p a b c x y : Point}

private lemma flipArea (p a b : Point) : area p a b = -area p b a := by
  unfold area
  ring

private lemma cycleArea (p a b : Point) : area p a b = area a b p := by
  unfold area
  ring

@[simp] private lemma area₁ (a b : Point) : area a a b = 0 := by simp [area]
@[simp] private lemma area₂ (a b : Point) : area a b a = 0 := by simp [area]
@[simp] private lemma area₃ (a b : Point) : area a b b = 0 := by simp [area, mul_comm]

private lemma reverseGood (h : Good S a b) : Good S b a := by
  refine ⟨h.1.symm, fun x hx ha hb => ?_, fun x hx y hy hc => h.2.2 x hx y hy ?_⟩
  · rw [cycleArea, flipArea]
    exact neg_ne_zero.mpr (h.2.1 x hx hb ha)
  · have rev (t : Point) : area b a t = -area a b t := by unfold area; ring
    rw [Cross, rev, rev, neg_mul_neg, mul_comm (area x y b)] at hc
    exact hc

private lemma mem_arcs : (a,b) ∈ arcs S ↔ a ∈ S ∧ b ∈ S ∧ Good S a b := by
  classical
  simp [arcs, and_assoc]

private lemma splitArea (p a b x : Point) :
    area x a b = area p a b + area p x a - area p x b := by
  unfold area
  ring

-- A clear ray inside a sector must stop before the opposite side.
private lemma before (h : Good S p x) (ha : a ∈ S) (hb : b ∈ S)
    (hab : 0 < area p a b) (hax : 0 < area p a x) (hxb : 0 < area p x b) :
    0 ≤ area x a b := by
  by_contra! hn
  apply h.2.2 a ha b hb
  rw [Cross, ← cycleArea p, ← cycleArea x, flipArea p x a]
  exact ⟨mul_neg_of_neg_of_pos (neg_neg_of_pos hax) hxb, mul_neg_of_pos_of_neg hab hn⟩

private def General (S : Finset Point) : Prop :=
  ∀ p ∈ S, ∀ x ∈ S, ∀ y ∈ S, p ≠ x → p ≠ y → x ≠ y → area p x y ≠ 0

private def Middle (p x y : Point) : Prop :=
  p ≠ x ∧ p ≠ y ∧ ∃ u v : ℝ, 0 < u ∧ 0 < v ∧
    ∀ t : Point, u * area p x t + v * area p y t = 0

private lemma middleOfLinear (hpx : p ≠ x) (hpy : p ≠ y)
    (u v : ℝ) (hu : 0 < u) (hv : 0 < v)
    (h₁ : u * (x.1 - p.1) + v * (y.1 - p.1) = 0)
    (h₂ : u * (x.2 - p.2) + v * (y.2 - p.2) = 0) : Middle p x y := by
  refine ⟨hpx, hpy, u, v, hu, hv, fun t => ?_⟩
  unfold area
  linear_combination (t.2 - p.2) * h₁ - (t.1 - p.1) * h₂

private lemma middleExists (h : ¬General S) :
    ∃ p ∈ S, ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ Middle p x y := by
  unfold General at h
  push Not at h
  obtain ⟨p, hp, x, hx, y, hy, hpx, hpy, hxy, he⟩ := h
  obtain ⟨t, ht, ht'⟩ : ∃ t : ℝ, x.1 - p.1 = t * (y.1 - p.1) ∧
      x.2 - p.2 = t * (y.2 - p.2) := by
    unfold area at he
    by_cases h₁ : y.1 - p.1 = 0
    · have h₂ : y.2 - p.2 ≠ 0 := fun e =>
        hpy (Prod.ext (sub_eq_zero.mp h₁).symm (sub_eq_zero.mp e).symm)
      rw [h₁, mul_zero, sub_zero] at he
      exact ⟨_, by rw [h₁, mul_zero]; exact (mul_eq_zero.mp he).resolve_right h₂,
        (div_mul_cancel₀ (x.2 - p.2) h₂).symm⟩
    · exact ⟨_, (div_mul_cancel₀ (x.1 - p.1) h₁).symm,
        by rw [div_mul_eq_mul_div, eq_div_iff h₁]; linarith⟩
  rcases lt_trichotomy t 0 with h₀ | h₀ | h₀
  · exact ⟨p, hp, x, hx, y, hy, hxy, middleOfLinear hpx hpy 1 (-t) one_pos (by linarith)
      (by linarith) (by linarith)⟩
  · rw [h₀, zero_mul] at ht ht'
    exact (hpx (Prod.ext (sub_eq_zero.mp ht).symm (sub_eq_zero.mp ht').symm)).elim
  rcases lt_trichotomy t 1 with h₁ | h₁ | h₁
  · exact ⟨x, hx, p, hp, y, hy, hpy, middleOfLinear hpx.symm hxy (1-t) t (by linarith) h₀
      (by linarith) (by linarith)⟩
  · exact (hxy (Prod.ext (by rw [h₁, one_mul] at ht; linarith)
      (by rw [h₁, one_mul] at ht'; linarith))).elim
  · exact ⟨y, hy, x, hx, p, hp, hpx.symm,
      middleOfLinear hxy.symm hpy.symm 1 (t-1) one_pos (by linarith)
      (by linarith) (by linarith)⟩

private lemma betweenSides (h : Middle p x y) (hya : 0 < area p y a) :
    0 < area p a x := by
  obtain ⟨_, _, u, v, hu, hv, eq⟩ := h
  rw [flipArea]
  exact neg_pos.mpr (neg_of_mul_neg_right (by linarith [eq a, mul_pos hv hya]) hu.le)

private lemma noTwo (hx : x ∈ S) (hy : y ∈ S) (h : Middle p x y)
    (ha : a ∈ S) (hb : b ∈ S) (ga : Good S p a) (gb : Good S p b)
    (hya : 0 < area p y a) (hyb : 0 < area p y b) (hab : 0 < area p a b) : False := by
  have h₁ := before ga hy hb hyb hya hab
  have h₂ := before gb ha hx (betweenSides h hya) hab (betweenSides h hyb)
  rw [flipArea, ← cycleArea y] at h₁
  rw [cycleArea, flipArea, ← cycleArea x] at h₂
  obtain ⟨_, _, u, v, hu, hv, eq⟩ := h
  have ex := mul_nonpos_of_nonneg_of_nonpos hu.le (neg_nonneg.mp h₂)
  have ey := mul_nonpos_of_nonneg_of_nonpos hv.le (neg_nonneg.mp h₁)
  rw [splitArea p] at ex ey
  linarith only [ex, ey, eq a, eq b, mul_pos (add_pos hu hv) hab]

open Classical in
private noncomputable def neighbours (S : Finset Point) (p : Point) : Finset Point :=
  S.filter (Good S p)

private lemma mem_nbr : a ∈ neighbours S p ↔ a ∈ S ∧ Good S p a := by
  classical
  exact mem_filter

private lemma fewNeighbours (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y)
    (h : Middle p x y) : (neighbours S p).card ≤ 2 := by
  classical
  have nz (a : Point) (ha : a ∈ neighbours S p) : area p y a ≠ 0 := by
    have g := (mem_nbr.mp ha).2
    by_cases e : y = a
    · subst a
      obtain ⟨hpx, _, u, v, _, hv, eq⟩ := h
      have he := eq x
      rw [area₃, mul_zero, zero_add] at he
      exact (g.2.1 x hx hpx.symm hxy ((mul_eq_zero.mp he).resolve_left hv.ne')).elim
    rw [flipArea]
    exact neg_ne_zero.mpr (g.2.1 y hy h.2.1.symm e)
  have oneSide (x y : Point) (hx : x ∈ S) (hy : y ∈ S) (h : Middle p x y)
      (a b : Point) (ha : a ∈ neighbours S p) (hb : b ∈ neighbours S p)
      (hya : 0 < area p y a) (hyb : 0 < area p y b) : a = b := by
    obtain ⟨ha, ga⟩ := mem_nbr.mp ha
    obtain ⟨hb, gb⟩ := mem_nbr.mp hb
    by_contra ne
    rcases lt_or_gt_of_ne (ga.2.1 b hb gb.1.symm (Ne.symm ne)) with e | e
    · exact noTwo hx hy h hb ha gb ga hyb hya (by rw [flipArea]; linarith)
    · exact noTwo hx hy h ha hb ga gb hya hyb e
  let f := fun a => 0 < area p y a
  have h₁ : ((neighbours S p).filter f).card ≤ 1 := by
    refine card_le_one.mpr fun a ha b hb => ?_
    exact oneSide x y hx hy h a b (mem_filter.mp ha).1 (mem_filter.mp hb).1
      (mem_filter.mp ha).2 (mem_filter.mp hb).2
  have h' : Middle p y x := by
    obtain ⟨hpx, hpy, u, v, hu, hv, eq⟩ := h
    exact ⟨hpy, hpx, v, u, hv, hu, fun t => by rw [add_comm, eq]⟩
  have h₂ : ((neighbours S p).filter fun a => ¬f a).card ≤ 1 := by
    have pos (a : Point) (ha : a ∈ (neighbours S p).filter fun a => ¬f a) :
        0 < area p x a := by
      obtain ⟨ha, he⟩ := mem_filter.mp ha
      obtain ⟨_, _, u, v, hu, hv, eq⟩ := h
      have neg := lt_of_le_of_ne (not_lt.mp he) (nz a ha)
      exact pos_of_mul_pos_right (by linarith only [eq a, mul_neg_of_pos_of_neg hv neg]) hu.le
    refine card_le_one.mpr fun a ha b hb => ?_
    exact oneSide y x hy hx h' a b (mem_filter.mp ha).1 (mem_filter.mp hb).1 (pos a ha) (pos b hb)
  have := card_filter_add_card_filter_not (s := neighbours S p) f
  omega

private structure Encloses (S : Finset Point) (p a b c : Point) : Prop where
  ha : a ∈ S
  hb : b ∈ S
  hc : c ∈ S
  ab : 0 < area p a b
  bc : 0 < area p b c
  ca : 0 < area p c a

private lemma Encloses.turn (h : Encloses S p a b c) : Encloses S p b c a :=
  ⟨h.hb, h.hc, h.ha, h.bc, h.ca, h.ab⟩

private lemma areaNe (h : 0 < area p a b) : p ≠ a ∧ p ≠ b ∧ a ≠ b :=
  ⟨by rintro rfl; simp at h, by rintro rfl; simp at h, by rintro rfl; simp at h⟩

private lemma positiveReverse (h : area p a b < 0) : 0 < area p b a := by
  rw [flipArea]
  exact neg_pos.mpr h

private lemma findInside (g : General S) (hp : p ∈ S) (many : 2 < (neighbours S p).card) :
    ∃ q ∈ S, ∃ a b c, Encloses S q a b c := by
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := two_lt_card.mp many
  have orient (a b : Point) (ha : a ∈ neighbours S p) (hb : b ∈ neighbours S p)
      (e : a ≠ b) : 0 < area p a b ∨ 0 < area p b a := by
    obtain ⟨hb, gb⟩ := mem_nbr.mp hb
    exact (lt_or_gt_of_ne ((mem_nbr.mp ha).2.2.1 b hb gb.1.symm e.symm)).symm.imp_right
      positiveReverse
  have triple (a b c : Point) (ha : a ∈ neighbours S p) (hb : b ∈ neighbours S p)
      (hc : c ∈ neighbours S p) (ab : 0 < area p a b) (bc : 0 < area p b c) :
      ∃ q ∈ S, ∃ u v w, Encloses S q u v w := by
    obtain ⟨ha, ga⟩ := mem_nbr.mp ha
    obtain ⟨hb, gb⟩ := mem_nbr.mp hb
    obtain ⟨hc, gc⟩ := mem_nbr.mp hc
    rcases lt_trichotomy (area p a c) 0 with h | h | h
    · exact ⟨p, hp, a, b, c, ha, hb, hc, ab, bc, positiveReverse h⟩
    · have e : a ≠ c := by
        rintro rfl
        rw [flipArea] at bc
        linarith
      exact (ga.2.1 c hc gc.1.symm e.symm h).elim
    · have pos := lt_of_le_of_ne (before gb ha hc h ab bc)
        (g b hb a ha c hc (areaNe ab).2.2.symm (areaNe bc).2.2 (areaNe h).2.2).symm
      exact ⟨b, hb, p, a, c, hp, ha, hc, by rwa [cycleArea], pos, by rwa [← cycleArea p]⟩
  rcases orient a b ha hb hab with ab | ba
  · rcases orient b c hb hc hbc with bc | cb
    · exact triple a b c ha hb hc ab bc
    rcases orient a c ha hc hac with ac | ca
    · exact triple a c b ha hc hb ac cb
    · exact triple c a b hc ha hb ca ab
  · rcases orient a c ha hc hac with ac | ca
    · exact triple b a c hb ha hc ba ac
    rcases orient b c hb hc hbc with bc | cb
    · exact triple b c a hb hc ha bc ca
    · exact triple c b a hc hb ha cb ba

private def Minimal (S : Finset Point) (p a b c : Point) : Prop :=
  Encloses S p a b c ∧
    ∀ u v w, Encloses S p u v w → area a b c ≤ area u v w

private lemma rotate (h : Minimal S p a b c) : Minimal S p b c a :=
  ⟨h.1.turn, fun u v w e => by rw [← cycleArea]; exact h.2 u v w e⟩

private lemma chooseSmallest (ex : ∃ a b c, Encloses S p a b c) :
    ∃ a b c, Minimal S p a b c := by
  classical
  let T := (S ×ˢ S ×ˢ S).filter fun t => Encloses S p t.1 t.2.1 t.2.2
  have mem (a b c : Point) (h : Encloses S p a b c) : (a, b, c) ∈ T :=
    mem_filter.mpr ⟨mem_product.mpr ⟨h.ha, mem_product.mpr ⟨h.hb, h.hc⟩⟩, h⟩
  obtain ⟨a, b, c, h⟩ := ex
  obtain ⟨⟨u, v, w⟩, he, hmin⟩ := T.exists_min_image
    (fun t => area t.1 t.2.1 t.2.2) ⟨_, mem a b c h⟩
  exact ⟨u, v, w, (mem_filter.mp he).2, fun i j k e => hmin _ (mem i j k e)⟩

private lemma sumArea (p a b c : Point) :
    area a b c = area p a b + area p b c + area p c a := by
  unfold area
  ring

private lemma brackets (p a b c x : Point) :
    area p a b * area p x c = area p a x * area p b c - area p x b * area p c a := by
  unfold area
  ring

-- In the sector from A to B, every further point lies beyond AB.
private lemma beyond (g : General S) (hp : p ∈ S) (m : Minimal S p a b c)
    (hx : x ∈ S) (ax : 0 < area p a x) (xb : 0 < area p x b) : area x a b < 0 := by
  obtain ⟨⟨ha, hb, hc, ab, bc, ca⟩, small⟩ := m
  by_contra! wrong
  have h : area p a x + area p x b ≤ area p a b := by
    rw [splitArea p, flipArea p x a] at wrong
    linarith
  have id := brackets p a b c x
  have xc : x ≠ c := by
    rintro rfl
    rw [flipArea] at ca
    linarith
  rcases lt_or_gt_of_ne (g p hp x hx c hc (areaNe ax).2.1 (areaNe bc).2.1 xc) with e | e
  · have lt : area p c x < area p c a := by
      apply lt_of_mul_lt_mul_left _ ab.le
      rw [flipArea p c x]
      linarith only [id, mul_pos ax bc, mul_pos (show 0 < area p a b - area p x b by
        linarith only [h, ax]) ca]
    have le := small x b c ⟨hx, hb, hc, xb, bc, positiveReverse e⟩
    rw [sumArea p, sumArea p x] at le
    linarith
  · have lt : area p x c < area p b c := by
      apply lt_of_mul_lt_mul_left _ ab.le
      linarith only [id, mul_pos xb ca, mul_pos (show 0 < area p a b - area p a x by
        linarith only [h, xb]) bc]
    have le := small a x c ⟨ha, hx, hc, ax, e, ca⟩
    rw [sumArea p, sumArea p a x] at le
    linarith

private def Sector (p a b x : Point) : Prop := 0 < area p a x ∧ 0 < area p x b

private lemma locate (g : General S) (hp : p ∈ S) (m : Minimal S p a b c)
    (hx : x ∈ S) (xp : x ≠ p) (xa : x ≠ a) (xb : x ≠ b) (xc : x ≠ c) :
    Sector p a b x ∨ Sector p b c x ∨ Sector p c a x := by
  obtain ⟨ha, hb, hc, ab, bc, ca⟩ := m.1
  have id := brackets p a b c x
  rw [flipArea p x c, flipArea p x b] at id
  have side (u : Point) (hu : u ∈ S) (pu : p ≠ u) (xu : x ≠ u) :=
    lt_or_gt_of_ne (g p hp u hu x hx pu xp.symm xu.symm)
  rcases side a ha (areaNe ab).1 xa with a' | a'
  · rcases side b hb (areaNe bc).1 xb with b' | b'
    · rcases side c hc (areaNe ca).1 xc with c' | c'
      · linarith only [id, mul_neg_of_pos_of_neg ab c', mul_neg_of_pos_of_neg bc a',
          mul_neg_of_pos_of_neg ca b']
      · exact .inr (.inr ⟨c', positiveReverse a'⟩)
    · rcases side c hc (areaNe ca).1 xc with c' | c'
      · exact .inr (.inl ⟨b', positiveReverse c'⟩)
      · exact .inr (.inr ⟨c', positiveReverse a'⟩)
  · rcases side b hb (areaNe bc).1 xb with b' | b'
    · exact .inl ⟨a', positiveReverse b'⟩
    rcases side c hc (areaNe ca).1 xc with c' | c'
    · exact .inr (.inl ⟨b', positiveReverse c'⟩)
    · linarith only [id, mul_pos ab c', mul_pos bc a', mul_pos ca b']

private lemma defeats (g : General S) (hp : p ∈ S) (m : Minimal S p a b c) (hx : x ∈ S)
    (sec : Sector p a b x) : ¬Good S p x ∧ ¬Good S a b := by
  have h := beyond g hp m hx sec.1 sec.2
  refine ⟨fun good => (not_lt.mpr (before good m.1.ha m.1.hb m.1.ab sec.1 sec.2)) h,
    fun good => good.2.2 p hp x hx ?_⟩
  rw [Cross, ← cycleArea p, ← cycleArea x, flipArea p x a]
  exact ⟨mul_neg_of_pos_of_neg m.1.ab h, mul_neg_of_neg_of_pos (neg_neg_of_pos sec.1) sec.2⟩

-- Suppose XY enters ABC through AB. If it misses the spoke PB, its endpoint Y
-- must be in the interior of PAB. The signs below are for this orientation.
private lemma entry {P Q A B X Y xb yb ay : ℝ}
    (hp : 0 < P) (hq : 0 < Q) (ha : 0 < A) (hb : 0 < B) (hx : 0 < X) (hy : 0 < Y)
    (ex : (X + Y) * xb = B * Q + X * (B + P))
    (ey : (X + Y) * yb = B * Q - Y * (B + P))
    (ea : (X + Y) * ay = A * Q + Y * (P - A))
    (safe : 0 < xb → 0 < yb) (outside : 0 < ay → 0 < yb → False) : False := by
  have xy := add_pos hx hy
  have x' : 0 < xb := pos_of_mul_pos_right (ex.symm ▸
    add_pos (mul_pos hb hq) (mul_pos hx (add_pos hb hp))) xy.le
  have y' := safe x'
  have lt : Y < Q := by
    apply lt_of_mul_lt_mul_left _ hb.le
    linarith only [mul_pos xy y', ey, mul_pos hy hp]
  refine outside (pos_of_mul_pos_right ?_ xy.le) y'
  linarith only [ea, mul_pos hy hp, mul_pos ha (sub_pos.mpr lt)]

private lemma determinants (p a b x y : Point) :
    let P := area x y p
    let Q := area p a b
    let A := area x y a
    let B := -area x y b
    let X := -area a b x
    let Y := area a b y
    (X + Y) * area p x b = B * Q + X * (B + P) ∧
    (X + Y) * area p y b = B * Q - Y * (B + P) ∧
    (X + Y) * area p a y = A * Q + Y * (P - A) := by
  dsimp
  unfold area
  constructor
  · ring
  constructor <;> ring

private lemma safeSide (h : Good S p b) (hx : x ∈ S) (hy : y ∈ S) (yp : y ≠ p)
    (pos : 0 < area x y p) (neg : area x y b < 0) (xb : 0 < area p x b) :
    0 < area p y b := by
  have yb : y ≠ b := by rintro rfl; simp at neg
  rcases lt_or_gt_of_ne (h.2.1 y hy yp yb) with e | e
  · exact positiveReverse e
  apply (h.2.2 x hx y hy).elim
  rw [Cross, flipArea p b x]
  exact ⟨mul_neg_of_neg_of_pos (neg_neg_of_pos xb) e, mul_neg_of_pos_of_neg pos neg⟩

private lemma uncrossed (g : General S) (hp : p ∈ S) (m : Minimal S p a b c)
    (ga : Good S p a) (gb : Good S p b) (hx : x ∈ S) (hy : y ∈ S)
    (xp : x ≠ p) (yp : y ≠ p) (pos : 0 < area x y p) (cross : Cross a b x y) : False := by
  have id : area x y a - area x y b = area a b y - area a b x := by unfold area; ring
  rcases mul_neg_iff.mp cross.2 with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · obtain ⟨hx', hy'⟩ : area a b x < 0 ∧ 0 < area a b y := by
      rcases mul_neg_iff.mp cross.1 with e | e
      · linarith [e.1, e.2]
      · exact e
    obtain ⟨ex, ey, ea⟩ := determinants p a b x y
    refine entry pos m.1.ab ha (neg_pos.mpr hb) (neg_pos.mpr hx') hy' ex ey ea
      (safeSide gb hx hy yp pos hb) fun ay yb => ?_
    exact (not_lt.mpr hy'.le) (by rw [← cycleArea y]; exact beyond g hp m hy ay yb)
  · obtain ⟨hx', hy'⟩ : 0 < area a b x ∧ area a b y < 0 := by
      rcases mul_neg_iff.mp cross.1 with e | e
      · exact e
      · linarith [e.1, e.2]
    have rev (s t u : Point) : area t s u = -area s t u := by unfold area; ring
    obtain ⟨ex, ey, ea⟩ := determinants p b a y x
    rw [rev x y, rev x y, rev a b, rev a b] at ex ey
    rw [rev x y, rev x y, rev a b, rev a b] at ea
    refine entry (xb := -area p y a) (yb := -area p x a) (ay := -area p b x)
      pos m.1.ab hb (neg_pos.mpr ha) (neg_pos.mpr hy') hx'
      ?_ ?_ ?_ ?_ ?_
    · rw [flipArea p b] at ex
      linear_combination ex
    · rw [flipArea p b] at ey
      linear_combination ey
    · rw [flipArea p b a] at ea
      linear_combination ea
    · intro ya
      by_contra! contra
      have xne : x ≠ a := by rintro rfl; simp at ha
      have ax : 0 < area p x a := lt_of_le_of_ne (by linarith)
        (by rw [flipArea]; exact (neg_ne_zero.mpr (ga.2.1 x hx xp xne)).symm)
      linarith [safeSide ga hx hy yp pos ha ax]
    · rw [← flipArea p x b, ← flipArea p a x]
      intro xb ax
      exact (not_lt.mpr hx'.le) (by rw [← cycleArea x]; exact beyond g hp m hx ax xb)

private lemma sideClears (g : General S) (hp : p ∈ S) (m : Minimal S p a b c)
    (ga : Good S p a) (gb : Good S p b) : (a, b) ∈ arcs (S.erase p) := by
  obtain ⟨ha, hb, _, ab, _, _⟩ := m.1
  obtain ⟨pa, pb, ne⟩ := areaNe ab
  refine mem_arcs.mpr ⟨mem_erase.mpr ⟨pa.symm, ha⟩, mem_erase.mpr ⟨pb.symm, hb⟩, ne,
    fun x hx xa xb => g a ha b hb x (mem_of_mem_erase hx) ne xa.symm xb.symm, ?_⟩
  intro x hx y hy cross
  obtain ⟨xp, hx⟩ := mem_erase.mp hx
  obtain ⟨yp, hy⟩ := mem_erase.mp hy
  have xy : x ≠ y := by
    rintro rfl
    exact (not_lt.mpr (mul_self_nonneg _)) cross.1
  rcases lt_or_gt_of_ne (g x hx y hy p hp xy xp yp) with h | h
  · have rev (z : Point) : area y x z = -area x y z := by unfold area; ring
    apply uncrossed g hp m ga gb hy hx yp xp (by rw [rev]; exact neg_pos.mpr h)
    rwa [Cross, rev, rev, neg_mul_neg, mul_comm (area a b y)]
  · exact uncrossed g hp m ga gb hx hy xp yp h cross

private lemma triangleGain (g : General S) (hp : p ∈ S) (m : Minimal S p a b c)
    (many : 2 < (neighbours S p).card) (size : 4 < S.card) :
    (neighbours S p).card ≤ 3 ∧
    ∃ u v : Point, (u,v) ∈ arcs (S.erase p) ∧ ¬Good S u v := by
  classical
  have sub : neighbours S p ⊆ {a, b, c} := by
    intro x he
    obtain ⟨hx, gx⟩ := mem_nbr.mp he
    by_contra ne
    simp only [mem_insert, mem_singleton, not_or] at ne
    rcases locate g hp m hx gx.1.symm ne.1 ne.2.1 ne.2.2 with s | s | s
    · exact (defeats g hp m hx s).1 gx
    · exact (defeats g hp (rotate m) hx s).1 gx
    · exact (defeats g hp (rotate (rotate m)) hx s).1 gx
  have eq := eq_of_subset_of_card_le sub (card_le_three.trans many)
  have ga := (mem_nbr.mp (show a ∈ neighbours S p by simp [eq])).2
  have gb := (mem_nbr.mp (show b ∈ neighbours S p by simp [eq])).2
  have gc := (mem_nbr.mp (show c ∈ neighbours S p by simp [eq])).2
  refine ⟨(card_le_card sub).trans card_le_three, ?_⟩
  have ht : (insert p ({a,b,c} : Finset Point)).card < S.card :=
    lt_of_le_of_lt ((card_insert_le _ _).trans (Nat.add_le_add_right card_le_three 1)) size
  obtain ⟨x, hx, ne⟩ := exists_mem_notMem_of_card_lt_card ht
  simp only [mem_insert, mem_singleton, not_or] at ne
  rcases locate g hp m hx ne.1 ne.2.1 ne.2.2.1 ne.2.2.2 with s | s | s
  · exact ⟨a, b, sideClears g hp m ga gb, (defeats g hp m hx s).2⟩
  · exact ⟨b, c, sideClears g hp (rotate m) gb gc, (defeats g hp (rotate m) hx s).2⟩
  · exact ⟨c, a, sideClears g hp (rotate (rotate m)) gc ga,
      (defeats g hp (rotate (rotate m)) hx s).2⟩

-- Keep the arcs with both endpoints different from P, and count the rest in pairs.
private lemma deletePoint (S : Finset Point) (p : Point) :
    ∃ T ⊆ arcs (S.erase p), T ⊆ arcs S ∧
      (arcs S).card ≤ T.card + 2 * (neighbours S p).card := by
  classical
  let T := (arcs S).filter fun e => e.1 ≠ p ∧ e.2 ≠ p
  let N := neighbours S p
  have ht : T ⊆ arcs (S.erase p) := by
    rintro ⟨a, b⟩ he
    obtain ⟨he, ap, bp⟩ := mem_filter.mp he
    obtain ⟨ha, hb, ne, col, cross⟩ := mem_arcs.mp he
    exact mem_arcs.mpr ⟨mem_erase.mpr ⟨ap, ha⟩, mem_erase.mpr ⟨bp, hb⟩, ne,
      fun x hx => col x (mem_of_mem_erase hx),
      fun x hx y hy => cross x (mem_of_mem_erase hx) y (mem_of_mem_erase hy)⟩
  have sub : arcs S ⊆ T ∪ (({p} ×ˢ N) ∪ (N ×ˢ {p})) := by
    rintro ⟨a, b⟩ he
    obtain ⟨ha, hb, good⟩ := mem_arcs.mp he
    by_cases ap : a = p
    · subst a
      exact mem_union_right _ (mem_union_left _ (mem_product.mpr
        ⟨mem_singleton_self _, mem_nbr.mpr ⟨hb, good⟩⟩))
    by_cases bp : b = p
    · subst b
      exact mem_union_right _ (mem_union_right _ (mem_product.mpr
        ⟨mem_nbr.mpr ⟨ha, reverseGood good⟩, mem_singleton_self _⟩))
    exact mem_union_left _ (mem_filter.mpr ⟨he, ap, bp⟩)
  refine ⟨T, ht, filter_subset _ _, (card_le_card sub).trans ((card_union_le _ _).trans ?_)⟩
  apply Nat.add_le_add_left
  exact (card_union_le _ _).trans (by simp [N, two_mul])

private lemma step (size : 4 < S.card) :
    ∃ p ∈ S, (arcs S).card ≤ (arcs (S.erase p)).card + 4 := by
  classical
  by_cases few : ∃ p ∈ S, (neighbours S p).card ≤ 2
  · obtain ⟨p, hp, few⟩ := few
    obtain ⟨T, ht, _, count⟩ := deletePoint S p
    exact ⟨p, hp, by have := card_le_card ht; omega⟩
  push Not at few
  have g : General S := by
    by_contra bad
    obtain ⟨p, hp, x, hx, y, hy, xy, mid⟩ := middleExists bad
    exact (few p hp).not_ge (fewNeighbours hx hy xy mid)
  obtain ⟨q, hq⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨p, hp, ex⟩ := findInside g hq (few q hq)
  obtain ⟨a, b, c, m⟩ := chooseSmallest ex
  obtain ⟨three, u, v, he, bad⟩ := triangleGain g hp m (few p hp) size
  obtain ⟨T, ht, hs, count⟩ := deletePoint S p
  obtain ⟨hu, hv, good⟩ := mem_arcs.mp he
  have dis : Disjoint T {(u,v), (v,u)} := by
    apply disjoint_left.mpr
    rintro z hz h
    rcases mem_insert.mp h with rfl | h
    · exact bad (mem_arcs.mp (hs hz)).2.2
    rw [mem_singleton.mp h] at hz
    exact bad (reverseGood (mem_arcs.mp (hs hz)).2.2)
  have le : T ∪ {(u,v), (v,u)} ⊆ arcs (S.erase p) :=
    union_subset ht (insert_subset he (singleton_subset_iff.mpr
      (mem_arcs.mpr ⟨hv, hu, reverseGood good⟩)))
  have gain := card_le_card le
  rw [card_union_of_disjoint dis, card_pair (by simp [good.1])] at gain
  exact ⟨p, hp, by omega⟩

private lemma upper (n : ℕ) (hn : 4 ≤ n) (S : Finset Point) (hs : S.card = n) :
    (arcs S).card ≤ 2 * (2 * n - 2) := by
  induction n, hn using Nat.le_induction generalizing S with
  | base =>
    have sub : arcs S ⊆ S.offDiag := by
      rintro ⟨x, y⟩ h
      obtain ⟨hx, hy, good⟩ := mem_arcs.mp h
      exact mem_offDiag.mpr ⟨hx, hy, good.1⟩
    exact (card_le_card sub).trans (by rw [offDiag_card, hs])
  | succ n hn ih =>
    obtain ⟨p, hp, le⟩ := step (S := S) (by omega)
    have := ih (S.erase p) (by rw [card_erase_of_mem hp, hs]; rfl)
    omega

-- A convex arc, viewed from below all of its chords.
private noncomputable def vertex (n i : ℕ) : Point :=
  (i, if i = 0 then 0 else (i : ℝ) ^ 2 + (n : ℝ) ^ 2 + 1)

private lemma vertex_inj (n : ℕ) : Function.Injective (vertex n) := by
  intro i j h
  have h' : (i : ℝ) = j := congrArg Prod.fst h
  exact_mod_cast h'

private lemma intercept {n i j : ℕ} (hi : i < n) (hj : j < n) :
    0 < (n : ℝ) ^ 2 + 1 - i * (j : ℝ) := by
  have h : (i : ℝ) * j ≤ n * (n : ℝ) := by exact_mod_cast Nat.mul_le_mul hi.le hj.le
  linarith

private lemma origin_area (n : ℕ) {i j : ℕ} (hi : i ≠ 0) (hj : j ≠ 0) :
    area (vertex n 0) (vertex n i) (vertex n j) =
      -((j : ℝ) - i) * ((n : ℝ) ^ 2 + 1 - i * (j : ℝ)) := by
  simp [area, vertex, hi, hj]
  ring

private lemma parabola_area (n : ℕ) {i j k : ℕ} (hi : i ≠ 0) (hj : j ≠ 0) (hk : k ≠ 0) :
    area (vertex n i) (vertex n j) (vertex n k) =
      ((j : ℝ) - i) * (((k : ℝ) - i) * ((k : ℝ) - j)) := by
  simp [area, vertex, hi, hj, hk]
  ring

private lemma spoke {n i j k : ℕ} (hi : i < n) (hj : j < n) (hk : k < n) (ip : i ≠ 0) :
    ¬Cross (vertex n 0) (vertex n i) (vertex n j) (vertex n k) := by
  rintro ⟨radial, chord⟩
  obtain rfl | jp := eq_or_ne j 0
  · simp at radial
  obtain rfl | kp := eq_or_ne k 0
  · simp at radial
  rw [origin_area n ip jp, origin_area n ip kp, mul_mul_mul_comm, neg_mul_neg] at radial
  have sep := neg_of_mul_neg_left radial (mul_pos (intercept hi hj) (intercept hi hk)).le
  rw [← cycleArea, origin_area n jp kp, parabola_area n jp kp ip, mul_mul_mul_comm] at chord
  have nonpos : ((i : ℝ) - j) * ((i : ℝ) - k) ≤ 0 := by nlinarith
  exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos
    (by rw [neg_mul]; exact neg_nonpos.mpr (mul_self_nonneg _))
    (mul_nonpos_of_nonneg_of_nonpos (intercept hj hk).le nonpos))) chord

private noncomputable def exampleSet (n : ℕ) := (range n).image (vertex n)

private lemma clearSpoke {n i : ℕ} (hi : i < n) (ip : i ≠ 0) :
    Good (exampleSet n) (vertex n 0) (vertex n i) := by
  refine ⟨(vertex_inj n).ne ip.symm, ?_, ?_⟩
  · intro x hx x0 xi
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
    have jp : j ≠ 0 := fun h => x0 (by rw [h])
    have ji : (j : ℝ) ≠ i := by exact_mod_cast (fun h : j = i => xi (by rw [h]))
    rw [origin_area n ip jp]
    exact mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr ji))
      (intercept hi (mem_range.mp hj)).ne'
  · intro x hx y hy
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hy
    exact spoke hi (mem_range.mp hj) (mem_range.mp hk) ip

private lemma chord_sign {n i j k l : ℕ} (ip : i ≠ 0) (ij : i < j)
    (hk : k < n) (hl : l < n) (kp : k ≠ 0) (lp : l ≠ 0)
    (adj : j = i + 1 ∨ (i = 1 ∧ j = n - 1)) :
    0 ≤ area (vertex n i) (vertex n j) (vertex n k) *
         area (vertex n i) (vertex n j) (vertex n l) := by
  have jp : j ≠ 0 := by omega
  rw [parabola_area n ip jp kp, parabola_area n ip jp lp, mul_mul_mul_comm]
  apply mul_nonneg (mul_self_nonneg _)
  rcases adj with rfl | ⟨rfl, rfl⟩
  · have sign (m : ℕ) : 0 ≤ ((m : ℝ) - i) * ((m : ℝ) - ↑(i + 1 : ℕ)) := by
      rcases le_or_gt m i with h | h
      · apply mul_nonneg_of_nonpos_of_nonpos <;> apply sub_nonpos.mpr <;> exact_mod_cast
          (by omega : _)
      · apply mul_nonneg <;> apply sub_nonneg.mpr <;> exact_mod_cast (by omega : _)
    exact mul_nonneg (sign k) (sign l)
  · apply mul_nonneg_of_nonpos_of_nonpos <;> apply mul_nonpos_of_nonneg_of_nonpos
    · exact sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ k by omega))
    · exact sub_nonpos.mpr (by exact_mod_cast (show k ≤ n - 1 by omega))
    · exact sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ l by omega))
    · exact sub_nonpos.mpr (by exact_mod_cast (show l ≤ n - 1 by omega))

private lemma clearChord {n i j : ℕ} (ip : i ≠ 0) (ij : i < j) (hj : j < n)
    (adj : j = i + 1 ∨ (i = 1 ∧ j = n - 1)) :
    Good (exampleSet n) (vertex n i) (vertex n j) := by
  have hi := ij.trans hj
  have jp : j ≠ 0 := by omega
  have ji : (j : ℝ) ≠ i := by exact_mod_cast ij.ne'
  refine ⟨(vertex_inj n).ne ij.ne, ?_, ?_⟩
  · intro x hx xi xj
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hx
    obtain rfl | kp := eq_or_ne k 0
    · rw [← cycleArea, origin_area n ip jp]
      exact mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr ji)) (intercept hi hj).ne'
    have ki : (k : ℝ) ≠ i := by exact_mod_cast (fun h : k = i => xi (by rw [h]))
    have kj : (k : ℝ) ≠ j := by exact_mod_cast (fun h : k = j => xj (by rw [h]))
    rw [parabola_area n ip jp kp]
    exact mul_ne_zero (sub_ne_zero.mpr ji)
      (mul_ne_zero (sub_ne_zero.mpr ki) (sub_ne_zero.mpr kj))
  · intro x hx y hy hc
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hx
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hy
    replace hk := mem_range.mp hk
    replace hl := mem_range.mp hl
    obtain rfl | kp := eq_or_ne k 0
    · obtain rfl | lp := eq_or_ne l 0
      · simp [Cross] at hc
      exact spoke hl hi hj lp hc.symm
    obtain rfl | lp := eq_or_ne l 0
    · have rev (t : Point) : area (vertex n k) (vertex n 0) t =
          -area (vertex n 0) (vertex n k) t := by unfold area; ring
      rw [Cross, rev, rev, neg_mul_neg, mul_comm (area _ _ (vertex n k))] at hc
      exact spoke hk hi hj kp hc.symm
    exact (not_lt_of_ge (chord_sign ip ij hk hl kp lp adj)) hc.1

/-- Use both orientations of every listed edge. -/
private lemma double_count (n : ℕ) (L : Finset (ℕ × ℕ))
    (valid : ∀ e ∈ L, e.1 < e.2 ∧ e.2 < n ∧
      (e.1 = 0 ∨ e.2 = e.1 + 1 ∨ e.1 = 1 ∧ e.2 = n - 1)) :
    2 * L.card ≤ (arcs (exampleSet n)).card := by
  classical
  let f := Prod.map (vertex n) (vertex n)
  have inj : Function.Injective f := Function.Injective.prodMap (vertex_inj n) (vertex_inj n)
  have dis : Disjoint (L.image f) (L.image (Prod.swap ∘ f)) := by
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨⟨i, j⟩, he, rfl⟩ := mem_image.mp hz
    obtain ⟨⟨k, l⟩, hd, eq⟩ := mem_image.mp hz'
    have e : (l, k) = (i, j) := inj eq
    have h := (valid (i, j) he).1
    have h' := (valid (k, l) hd).1
    simp only [Prod.mk.injEq] at e
    exact (lt_asymm h (show j < i from e.2 ▸ e.1 ▸ h'))
  have incl : L.image f ⊆ arcs (exampleSet n) := by
    intro z hz
    obtain ⟨⟨i, j⟩, he, rfl⟩ := mem_image.mp hz
    obtain ⟨ij, hj, kind⟩ := valid (i, j) he
    change i < j at ij
    change j < n at hj
    refine mem_arcs.mpr ⟨mem_image.mpr ⟨i, mem_range.mpr (ij.trans hj), rfl⟩,
      mem_image.mpr ⟨j, mem_range.mpr hj, rfl⟩, ?_⟩
    obtain rfl | ip := eq_or_ne i 0
    · exact clearSpoke hj ij.ne'
    exact clearChord ip ij hj (kind.resolve_left ip)
  have incl' : L.image (Prod.swap ∘ f) ⊆ arcs (exampleSet n) := by
    intro z hz
    obtain ⟨⟨i, j⟩, he, rfl⟩ := mem_image.mp hz
    obtain ⟨a, b, g⟩ := mem_arcs.mp (incl (mem_image.mpr ⟨(i,j), he, rfl⟩))
    exact mem_arcs.mpr ⟨b, a, reverseGood g⟩
  have h := card_le_card (union_subset incl incl')
  rw [card_union_of_disjoint dis, card_image_of_injective _ inj,
    card_image_of_injective _ (Prod.swap_injective.comp inj), ← two_mul] at h
  exact h

private lemma lower (n : ℕ) (hn : 4 ≤ n) :
    ∃ S : Finset Point, S.card = n ∧ 2 * (2 * n - 2) ≤ (arcs S).card := by
  classical
  let spokes := (range (n - 1)).image fun i => (0, i + 1)
  let links := (range (n - 2)).image fun i => (i + 1, i + 2)
  let L := insert (1, n - 1) (spokes ∪ links)
  have hdis : Disjoint spokes links := by
    apply disjoint_left.mpr
    rintro ⟨i,j⟩ h h'
    simp [spokes, links] at h h'
    omega
  have last : (1, n - 1) ∉ spokes ∪ links := by
    simp [spokes, links]
    omega
  have size : L.card = 2 * n - 2 := by
    unfold L
    rw [card_insert_of_notMem last, card_union_of_disjoint hdis]
    unfold spokes links
    rw [card_image_of_injective _ (by intro i j h; simpa using h),
      card_image_of_injective _ (by intro i j h; simpa using h), card_range, card_range]
    omega
  refine ⟨exampleSet n, ?_, ?_⟩
  · exact (card_image_of_injective _ (vertex_inj n)).trans (card_range n)
  rw [← size]
  apply double_count
  rintro ⟨i,j⟩ he
  simp only [L, spokes, links, mem_insert, mem_union, mem_image, mem_range, Prod.mk.injEq] at he
  simp only
  rcases he with h | ⟨k,hk,eq⟩ | ⟨k,hk,eq⟩ <;> omega


/-- The maximum number of clear segments is 2n − 2. Arcs count both directions. -/
public theorem solution (n : ℕ) (hn : 4 ≤ n) :
    (∀ S : Finset Point, S.card = n → (arcs S).card ≤ 2 * (2 * n - 2)) ∧
    ∃ S : Finset Point, S.card = n ∧ (arcs S).card = 2 * (2 * n - 2) := by
  obtain ⟨S, hs, attained⟩ := lower n hn
  exact ⟨upper n hn, S, hs, le_antisymm (upper n hn S hs) attained⟩

end Bariz.Turkey.MO2015.P3
