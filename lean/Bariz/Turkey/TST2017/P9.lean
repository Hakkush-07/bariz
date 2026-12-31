module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2017, Problem 9

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1455839p8375609)

## Restatement

Let $S$ be a set of $n$ points in the plane, no three collinear and no four
concyclic. A colouring of the points in red and white is called discrete if
there is a circle with all red points strictly inside it and all white points
strictly outside it. How many discrete colourings does $S$ have?

## Solution

**Answer.** $\displaystyle 1+n+\binom n2+\binom n3$.

For a point $P=(x,y)$ write
$$
F(P)=ax+by+c-x^2-y^2.
$$
Colour $P$ red if $F(P)>0$ and white if $F(P)<0$. Completing squares shows
that the positive region is an open disk whenever it is nonempty. Conversely
every disk arises this way. The all-white colouring is possible too, by taking
a disk far away from the points.

Let $N(m,r)$ count the colourings of $m$ points when $F$ must also vanish
at $r$ other specified points of $S$. Consider adding a new point $P$ to
the $m$ points. An old colouring extends in both ways exactly when it can be
realized with $F(P)=0$.

Indeed, if both extensions are possible, interpolate between the two triples
$(a,b,c)$ until $F(P)=0$. The strict signs at the old points are preserved.
Conversely, suppose $F(P)=0$. Then $r\le2$ since no four points lie on a
circle. Take a linear expression $L(x,y)=ux+vy+w$ vanishing at the $r$ specified
points but not at $P$. For two specified points use the line through them,
for one take any line through it missing $P$, and for none use $L=1$.
For sufficiently small $\varepsilon>0$, the functions $F\pm\varepsilon L$
give the two extensions. In particular every old colouring extends at least once.

Counting the extra extension gives
$$
N(m+1,r)=N(m,r)+N(m,r+1).
$$
We have $N(0,r)=1$ for $0\le r\le3$, since a circle can be drawn through
any three of the points, or through fewer. Also $N(m,r)=0$ for $r\ge4$.
Pascal's identity now gives $N(m,r)=\sum_{j=0}^{3-r}\binom mj$ for $r\le3$.
Taking $m=n$ and $r=0$ proves the result. $\square$

## Formalization

We allow a positive factor on $x^2+y^2$ so we can add positive multiples
of two functions without dividing by their sum. A colouring is represented
by the subset of its red points.
-/

namespace Bariz.Turkey.TST2017.P9

open Finset

public abbrev Point := ℝ × ℝ

@[expose] public noncomputable def distSq (p o : Point) : ℝ :=
  (p.1 - o.1) ^ 2 + (p.2 - o.2) ^ 2

public structure General (S : Finset Point) : Prop where
  lines : ∀ a ∈ S, ∀ b ∈ S, ∀ p ∈ S, a ≠ b → p ≠ a → p ≠ b →
    (b.1 - a.1) * (p.2 - a.2) - (b.2 - a.2) * (p.1 - a.1) ≠ 0
  circles : ∀ (o : Point) (R : ℝ) (T : Finset Point), T ⊆ S →
    (∀ p ∈ T, distSq p o = R) → T.card ≤ 3

@[expose] public def Discrete (S C : Finset Point) : Prop :=
  ∃ (o : Point) (r : ℝ), 0 < r ∧ ∀ p ∈ S,
    if p ∈ C then distSq p o < r ^ 2 else r ^ 2 < distSq p o

private abbrev Form := Point → ℝ

private def Quad (f : Form) : Prop :=
  ∃ a b c d : ℝ, 0 < d ∧ ∀ p, f p = a * p.1 + b * p.2 + c - d * (p.1 ^ 2 + p.2 ^ 2)

private def Linear (g : Form) : Prop :=
  ∃ a b c : ℝ, ∀ p, g p = a * p.1 + b * p.2 + c

private noncomputable def sign (C : Finset Point) (p : Point) : ℝ :=
  if p ∈ C then 1 else -1

private def Works (S R C : Finset Point) (f : Form) : Prop :=
  Quad f ∧ (∀ p ∈ R, f p = 0) ∧ ∀ p ∈ S, 0 < sign C p * f p

open Classical in
private noncomputable def patterns (S R : Finset Point) : Finset (Finset Point) :=
  S.powerset.filter fun C => ∃ f, Works S R C f

variable {U S R C : Finset Point} {p : Point} {f g : Form}

private lemma complete_square (h : Quad f) :
    ∃ (o : Point) (r d : ℝ), 0 < d ∧ ∀ p, f p = d * (r - distSq p o) := by
  obtain ⟨a, b, c, d, hd, h⟩ := h
  let o : Point := (a / (2 * d), b / (2 * d))
  refine ⟨o, c / d + o.1 ^ 2 + o.2 ^ 2, d, hd, fun p => ?_⟩
  rw [h]
  dsimp [distSq, o]
  field_simp
  ring

private lemma to_circle (h : Works S ∅ C f) : Discrete S C := by
  obtain ⟨o, r, d, hd, eq⟩ := complete_square h.1
  by_cases pos : 0 < r
  · refine ⟨o, Real.sqrt r, Real.sqrt_pos.mpr pos, fun p hp => ?_⟩
    rw [Real.sq_sqrt pos.le]
    have hs := h.2.2 p hp
    rw [eq, sign] at hs
    split_ifs at hs ⊢ <;> nlinarith
  · let M := ∑ p ∈ S, |p.1|
    refine ⟨(M + 2, 0), 1, one_pos, fun p hp => ?_⟩
    have white : p ∉ C := by
      intro hc
      have hs := h.2.2 p hp
      rw [eq, sign, ite_eq_left hc, one_mul] at hs
      have nn : 0 ≤ distSq p o := by unfold distSq; positivity
      exact hs.not_ge (mul_nonpos_of_nonneg_of_nonpos hd.le (by linarith))
    rw [ite_eq_right white]
    have bound : p.1 ≤ M := (le_abs_self _).trans
      (single_le_sum (f := fun q : Point => |q.1|) (fun _ _ => abs_nonneg _) hp)
    dsimp [distSq]
    nlinarith [sq_nonneg p.2]

private lemma as_pattern (h : Discrete S C) : ∃ f, Works S ∅ C f := by
  obtain ⟨o, r, _, h⟩ := h
  refine ⟨fun p => r ^ 2 - distSq p o, ?_, by simp, ?_⟩
  · refine ⟨2 * o.1, 2 * o.2, r ^ 2 - o.1 ^ 2 - o.2 ^ 2, 1, one_pos, fun p => ?_⟩
    unfold distSq
    ring
  · intro p hp
    specialize h p hp
    dsimp [sign]
    split_ifs at h ⊢ <;> linarith

private lemma few_zeros (h : General U) (sub : R ⊆ U) (q : Quad f)
    (z : ∀ x ∈ R, f x = 0) : R.card ≤ 3 := by
  obtain ⟨o, r, d, hd, eq⟩ := complete_square q
  apply h.circles o r R sub
  intro x hx
  have e := z x hx
  rw [eq] at e
  exact (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hd.ne')).symm

private lemma add_line (hf : Quad f) (hg : Linear g) {k : ℝ} (hk : 0 < k) :
    Quad (fun p => k * f p + g p) := by
  obtain ⟨a, b, c, d, hd, h⟩ := hf
  obtain ⟨u, v, w, e⟩ := hg
  refine ⟨k * a + u, k * b + v, k * c + w, k * d, mul_pos hk hd, fun p => ?_⟩
  simp only [h, e]
  ring

private lemma blend (hf : Quad f) (hg : Quad g) {k l : ℝ} (hk : 0 < k) (hl : 0 < l) :
    Quad (fun p => k * f p + l * g p) := by
  obtain ⟨a, b, c, d, hd, h⟩ := hf
  obtain ⟨u, v, w, z, hz, e⟩ := hg
  refine ⟨k * a + l * u, k * b + l * v, k * c + l * w, k * d + l * z,
    by positivity, fun p => ?_⟩
  simp only [h, e]
  ring

/-- A linear expression which is zero on the prescribed points but not at p. -/
private lemma direction (h : General U) (sub : R ⊆ U) (hp : p ∈ U) (ne : p ∉ R)
    (small : R.card ≤ 2) : ∃ g, Linear g ∧ (∀ x ∈ R, g x = 0) ∧ g p ≠ 0 := by
  rcases (show R.card = 0 ∨ R.card = 1 ∨ R.card = 2 by omega) with e | e | e
  · rw [card_eq_zero.mp e]
    exact ⟨fun _ => 1, ⟨0, 0, 1, fun _ => by simp⟩, by simp, one_ne_zero⟩
  · obtain ⟨a, rfl⟩ := card_eq_one.mp e
    by_cases hx : p.1 = a.1
    · have hy : p.2 ≠ a.2 := fun he => ne (mem_singleton.mpr (Prod.ext hx he))
      exact ⟨fun x => x.2 - a.2, ⟨0, 1, -a.2, fun _ => by ring⟩, by simp, sub_ne_zero.mpr hy⟩
    exact ⟨fun x => x.1 - a.1, ⟨1, 0, -a.1, fun _ => by ring⟩, by simp, sub_ne_zero.mpr hx⟩
  · obtain ⟨a, b, ab, rfl⟩ := card_eq_two.mp e
    let g (x : Point) := (b.1 - a.1) * (x.2 - a.2) - (b.2 - a.2) * (x.1 - a.1)
    have ha : a ∈ U := sub (by simp)
    have hb : b ∈ U := sub (by simp)
    simp only [mem_insert, mem_singleton, not_or] at ne
    refine ⟨g, ⟨a.2 - b.2, b.1 - a.1, a.1 * b.2 - a.2 * b.1, ?_⟩, ?_,
      h.lines a ha b hb p hp ab ne.1 ne.2⟩
    · intro x
      unfold g
      ring
    · intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> unfold g <;> ring

private lemma adjust (h : General U) (sub : R ⊆ U) (hp : p ∈ U) (ne : p ∉ R)
    (small : R.card ≤ 2) (v : ℝ) :
    ∃ g, Linear g ∧ (∀ x ∈ R, g x = 0) ∧ g p = v := by
  obtain ⟨g, hg, z, gp⟩ := direction h sub hp ne small
  let k := v / g p
  obtain ⟨a, b, c, e⟩ := hg
  refine ⟨fun x => k * g x, ⟨k * a, k * b, k * c, ?_⟩, ?_, div_mul_cancel₀ v gp⟩
  · intro x
    simp only [e]
    ring
  · intro x hx
    simp [z x hx]

private lemma through (h : General U) (sub : R ⊆ U) (small : R.card ≤ 3) :
    ∃ f, Quad f ∧ ∀ x ∈ R, f x = 0 := by
  induction R using Finset.induction_on with
  | empty =>
    exact ⟨fun p => -(p.1 ^ 2 + p.2 ^ 2), ⟨0, 0, 0, 1, one_pos, fun _ => by ring⟩, by simp⟩
  | @insert p R ne ih =>
    rw [card_insert_of_notMem ne] at small
    obtain ⟨hp, hr⟩ := insert_subset_iff.mp sub
    obtain ⟨f, hf, z⟩ := ih hr (by omega)
    obtain ⟨g, hg, gz, gp⟩ := adjust h hr hp ne (by omega) (-f p)
    refine ⟨_, add_line hf hg one_pos, ?_⟩
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · simp [gp]
    · simp [gz x hx, z x hx]

/-- Multiply f by enough to preserve all its strict signs when adding g. -/
private lemma dominate (h : Works S R C f) (hg : Linear g) (z : ∀ x ∈ R, g x = 0) :
    ∃ k : ℝ, Works S R C (fun x => k * f x + g x) := by
  let b (x : Point) := |sign C x * g x| / (sign C x * f x)
  have pos (x) (hx : x ∈ S) : 0 ≤ b x := div_nonneg (abs_nonneg _) (h.2.2 x hx).le
  let k := (∑ x ∈ S, b x) + 1
  have hk : 0 < k := add_pos_of_nonneg_of_pos (sum_nonneg pos) one_pos
  refine ⟨k, add_line h.1 hg hk, ?_, ?_⟩
  · intro x hx
    simp [h.2.1 x hx, z x hx]
  · intro x hx
    have lt : b x < k := lt_of_le_of_lt (single_le_sum pos hx) (lt_add_one _)
    have strict := (div_lt_iff₀ (h.2.2 x hx)).mp lt
    linarith only [strict, neg_le_abs (sign C x * g x)]

private def White (p : Point) (S R C : Finset Point) : Prop :=
  ∃ f, Works S R C f ∧ f p < 0

private def Red (p : Point) (S R C : Finset Point) : Prop :=
  ∃ f, Works S R C f ∧ 0 < f p

private lemma extensions (h : General U) (sub : R ⊆ U) (hp : p ∈ U) (ne : p ∉ R)
    (w : Works S (insert p R) C f) : White p S R C ∧ Red p S R C := by
  have pe := w.2.1 p (mem_insert_self ..)
  have size := few_zeros h (insert_subset_iff.mpr ⟨hp, sub⟩) w.1 w.2.1
  rw [card_insert_of_notMem ne] at size
  have old : Works S R C f :=
    ⟨w.1, fun x hx => w.2.1 x (mem_insert_of_mem hx), w.2.2⟩
  have place (v : ℝ) : ∃ F, Works S R C F ∧ F p = v := by
    obtain ⟨g, hg, z, val⟩ := adjust h sub hp ne (by omega) v
    obtain ⟨k, hk⟩ := dominate old hg z
    exact ⟨_, hk, by simp [pe, val]⟩
  obtain ⟨a, ha, ea⟩ := place (-1)
  obtain ⟨b, hb, eb⟩ := place 1
  exact ⟨⟨a, ha, by linarith⟩, b, hb, by linarith⟩

private lemma interpolate (white : White p S R C) (red : Red p S R C) :
    ∃ f, Works S (insert p R) C f := by
  obtain ⟨g, hg, gp⟩ := white
  obtain ⟨f, hf, fp⟩ := red
  have ng := neg_pos.mpr gp
  refine ⟨_, blend hf.1 hg.1 ng fp, ?_, ?_⟩
  · intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · ring
    · simp [hf.2.1 x hx, hg.2.1 x hx]
  · intro x hx
    have a := mul_pos ng (hf.2.2 x hx)
    have b := mul_pos fp (hg.2.2 x hx)
    linarith only [a, b]

private lemma either_colour (h : General U) (sub : R ⊆ U) (hp : p ∈ U) (ne : p ∉ R) :
    (White p S R C ∨ Red p S R C) ↔ ∃ f, Works S R C f := by
  constructor
  · rintro (⟨f, hf, _⟩ | ⟨f, hf, _⟩) <;> exact ⟨f, hf⟩
  · rintro ⟨f, hf⟩
    rcases lt_trichotomy (f p) 0 with neg | zero | pos
    · exact Or.inl ⟨f, hf, neg⟩
    · have on : Works S (insert p R) C f := by
        refine ⟨hf.1, ?_, hf.2.2⟩
        rw [forall_mem_insert]
        exact ⟨zero, hf.2.1⟩
      exact Or.inl (extensions h sub hp ne on).1
    · exact Or.inr ⟨f, hf, pos⟩

private lemma white_iff (ne : p ∉ C) :
    (∃ f, Works (insert p S) R C f) ↔ White p S R C := by
  unfold White
  apply exists_congr
  intro f
  simp only [Works, forall_mem_insert]
  have test : 0 < sign C p * f p ↔ f p < 0 := by simp [sign, ne]
  rw [test]
  tauto

private lemma red_iff (ne : p ∉ S) :
    (∃ f, Works (insert p S) R (insert p C) f) ↔ Red p S R C := by
  unfold Red
  apply exists_congr
  intro f
  have old : (∀ x ∈ S, 0 < sign (insert p C) x * f x) ↔
      ∀ x ∈ S, 0 < sign C x * f x := by
    apply forall_congr'
    intro x
    apply forall_congr'
    intro hx
    have diff : x ≠ p := fun e => ne (e ▸ hx)
    simp [sign, diff]
  have test : 0 < sign (insert p C) p * f p ↔ 0 < f p := by simp [sign]
  simp only [Works, forall_mem_insert, old, test]
  tauto

/-- Count colourings with the new point white and with the new point red.
Their overlap on the old points is the family with the new point on the boundary. -/
private lemma recurrence (h : General U) (sub : R ⊆ U) (hp : p ∈ U) (hr : p ∉ R)
    (hs : p ∉ S) :
    (patterns (insert p S) R).card = (patterns S R).card + (patterns S (insert p R)).card := by
  classical
  let A := S.powerset.filter (White p S R)
  let B := S.powerset.filter (Red p S R)
  have both : A ∩ B = patterns S (insert p R) := by
    ext C
    simp only [A, B, patterns, mem_inter, mem_filter]
    constructor
    · rintro ⟨⟨hc, hw⟩, _, hd⟩
      exact ⟨hc, interpolate hw hd⟩
    · rintro ⟨hc, f, hf⟩
      have e := extensions h sub hp hr hf
      exact ⟨⟨hc, e.1⟩, hc, e.2⟩
  have all : A ∪ B = patterns S R := by
    ext C
    simp only [A, B, patterns, mem_union, mem_filter, ← and_or_left,
      either_colour h sub hp hr]
  have miss (C : Finset Point) (hc : C ∈ S.powerset) : p ∉ C :=
    fun hx => hs (mem_powerset.mp hc hx)
  have split : patterns (insert p S) R = A ∪ B.image (insert p) := by
    rw [patterns, powerset_insert, filter_union, filter_image]
    congr 1
    · exact filter_congr fun C hc => white_iff (miss C hc)
    · exact congrArg (image (insert p)) (filter_congr fun _ _ => red_iff hs)
  have separate : Disjoint A (B.image (insert p)) := by
    apply disjoint_left.mpr
    intro C hc hd
    obtain ⟨D, _, rfl⟩ := mem_image.mp hd
    exact miss _ (mem_filter.mp hc).1 (mem_insert_self ..)
  have inject : Set.InjOn (insert p) (B : Set (Finset Point)) := by
    intro C hc D hd he
    have e := congrArg (fun T : Finset Point => T.erase p) he
    simpa only [erase_insert (miss _ (mem_filter.mp hc).1),
      erase_insert (miss _ (mem_filter.mp hd).1)] using e
  rw [split, card_union_of_disjoint separate, card_image_of_injOn inject, ← all, ← both]
  exact (card_union_add_card_inter A B).symm

private def ways (m r : ℕ) : ℕ :=
  if r = 0 then 1 + m + m.choose 2 + m.choose 3
  else if r = 1 then 1 + m + m.choose 2
  else if r = 2 then 1 + m
  else if r = 3 then 1
  else 0

private lemma pascal (m r : ℕ) : ways (m + 1) r = ways m r + ways m (r + 1) := by
  have two : (m + 1).choose 2 = m + m.choose 2 := by
    simpa using Nat.choose_succ_succ m 1
  have three : (m + 1).choose 3 = m.choose 2 + m.choose 3 := Nat.choose_succ_succ m 2
  match r with
  | 0 =>
    change 1 + (m + 1) + (m + 1).choose 2 + (m + 1).choose 3 =
      1 + m + m.choose 2 + m.choose 3 + (1 + m + m.choose 2)
    rw [two, three]
    ring
  | 1 =>
    change 1 + (m + 1) + (m + 1).choose 2 = 1 + m + m.choose 2 + (1 + m)
    rw [two]
    ring
  | 2 =>
    change 1 + (m + 1) = 1 + m + 1
    ring
  | 3 => rfl
  | _ + 4 => rfl

private lemma base (h : General U) (sub : R ⊆ U) :
    (patterns ∅ R).card = ways 0 R.card := by
  classical
  by_cases small : R.card ≤ 3
  · obtain ⟨f, hf, z⟩ := through h sub small
    have e : patterns ∅ R = {∅} := by
      have a : Works ∅ R ∅ f := ⟨hf, z, by simp⟩
      simp [patterns, show ∃ f, Works ∅ R ∅ f from ⟨f, a⟩]
    rw [e, card_singleton]
    simp only [ways, Nat.choose_zero_succ]
    split_ifs <;> omega
  · have e : patterns ∅ R = ∅ := by
      apply eq_empty_of_forall_notMem
      intro C hc
      obtain ⟨f, hf⟩ := (mem_filter.mp hc).2
      exact small (few_zeros h sub hf.1 hf.2.1)
    rw [e, card_empty]
    unfold ways
    split_ifs <;> omega

private lemma count (h : General U) (hs : S ⊆ U) (hr : R ⊆ U) (dis : Disjoint S R) :
    (patterns S R).card = ways S.card R.card := by
  induction S using Finset.induction_on generalizing R with
  | empty => exact base h hr
  | @insert p S ne ih =>
    obtain ⟨hp, sub⟩ := insert_subset_iff.mp hs
    have miss : p ∉ R := disjoint_left.mp dis (mem_insert_self ..)
    have d : Disjoint S R := disjoint_left.mpr fun _ hx => disjoint_left.mp dis
      (mem_insert_of_mem hx)
    have d' : Disjoint S (insert p R) := by
      apply disjoint_left.mpr
      intro x hx hy
      rcases mem_insert.mp hy with rfl | hy
      · exact ne hx
      · exact disjoint_left.mp d hx hy
    rw [recurrence h hr hp miss ne, ih sub hr d,
      ih sub (insert_subset_iff.mpr ⟨hp, hr⟩) d', card_insert_of_notMem ne,
      card_insert_of_notMem miss, pascal]

open Classical in
public theorem solution (S : Finset Point) (h : General S) :
    (S.powerset.filter (Discrete S)).card =
      1 + S.card + S.card.choose 2 + S.card.choose 3 := by
  have eq : S.powerset.filter (Discrete S) = patterns S ∅ := by
    apply filter_congr
    intro C _
    exact ⟨as_pattern, fun ⟨_, hf⟩ => to_circle hf⟩
  rw [eq, count h (Subset.refl _) (empty_subset _) (by simp)]
  rfl

end Bariz.Turkey.TST2017.P9
