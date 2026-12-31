module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-!
# Turkey Team Selection Test 2015, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1072720p4670796)

## Restatement

There are $2015$ points in the plane. All distances between distinct
pairs of points are different. Call the $22$ points closest to a given
point its neighbours. What is the largest number of points that can
have the same point as a neighbour?

## Solution

**Answer.** $110$.

Fix a point $O$. Among the points having $O$ as a neighbour, choose
a point $P$ farthest from $O$. Remove $P$ and all remaining points
closer to $P$ than $O$ is. This removes at most $22$ points.
Repeat until none remain.

Any two chosen points $P,Q$ satisfy $PQ>\max(OP,OQ)$, since the first
of them chosen did not remove the second and no distances are equal.
Hence $\angle POQ>60^\circ$. There can be at most five such rays, so
at most $5\cdot22=110$ points have $O$ as a neighbour.

Conversely, take a regular pentagon centered at $O$. Its side exceeds
its circumradius. Near each vertex put $22$ points, and put the remaining
$1904$ points far away. With sufficiently small clusters, each point in
a cluster is nearer to $O$ than to any point outside its own cluster
other than $O$ itself. Thus $O$ is among the $22$ nearest neighbours of
each of these $110$ points.

Choose the points one at a time. To keep all distances distinct we need
only avoid the perpendicular bisectors of the existing pairs and the
circles centered at existing points with radii equal to existing distances.
Finitely many lines, circles and points cannot cover an open disk.
$\square$

## Formalization

Translate the common neighbour to the origin. Distances are compared
by their squares. For the packing bound, fix one chosen ray. The other
rays lie in the remaining $240^\circ$ sector, which we divide into four
$60^\circ$ sectors by dot products and determinants. For the example we
use five integer approximations to the vertices and open unit squares.
-/

namespace Bariz.Turkey.TST2015.P2

open Finset

public abbrev Point := ℝ × ℝ

@[expose] public def sq (p q : Point) : ℝ :=
  (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

@[expose] public def Distinct (S : Finset Point) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a ≠ b → c ≠ d → sq a b = sq c d →
    (a = c ∧ b = d) ∨ (a = d ∧ b = c)

open Classical in
@[expose] public noncomputable def closer (S : Finset Point) (p : Point) : Finset Point :=
  S.filter fun q => q ≠ p ∧ sq p q < sq p 0

open Classical in
@[expose] public noncomputable def visitors (S : Finset Point) : Finset Point :=
  S.filter fun p => p ≠ 0 ∧ (closer S p).card < 22

variable {S T : Finset Point} {p q a : Point}

private lemma mem_vis : p ∈ visitors S ↔ p ∈ S ∧ p ≠ 0 ∧ (closer S p).card < 22 := by
  classical
  exact mem_filter

private lemma mem_close : q ∈ closer S p ↔ q ∈ S ∧ q ≠ p ∧ sq p q < sq p 0 := by
  classical
  exact mem_filter

private lemma swap (p q : Point) : sq p q = sq q p := by unfold sq; ring

private def Packed (T : Finset Point) : Prop :=
  (∀ p ∈ T, p ≠ 0) ∧ ∀ p ∈ T, ∀ q ∈ T, p ≠ q → sq p 0 < sq p q

-- Greedy selection from farthest to nearest.
private lemma selectFar (reg : Distinct S) (zero : 0 ∈ S) (sub : T ⊆ visitors S) :
    ∃ A : Finset Point, A ⊆ T ∧ Packed A ∧ T.card ≤ 22 * A.card := by
  classical
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with h | ht
    · subst T
      exact ⟨∅, empty_subset _, by simp [Packed], by simp⟩
    obtain ⟨p, hp, far⟩ := T.exists_max_image (fun p => sq p 0) ht
    obtain ⟨ps, pn, small⟩ := mem_vis.mp (sub hp)
    let U := T \ insert p (closer S p)
    have le : U ⊆ T := sdiff_subset
    have pu : p ∉ U := by simp [U]
    have lt : U ⊂ T := ⟨le, fun e => pu (e hp)⟩
    obtain ⟨A, asub, ha, bound⟩ := ih U lt (le.trans sub)
    have sep (q : Point) (hq : q ∈ U) : sq p 0 < sq p q := by
      obtain ⟨qs, qn, _⟩ := mem_vis.mp (sub (le hq))
      have miss := (mem_sdiff.mp hq).2
      have ne : q ≠ p := fun e => miss (mem_insert.mpr (.inl e))
      have dd : sq p q ≠ sq p 0 := by
        intro eq
        rcases reg p ps q qs p ps 0 zero ne.symm pn eq with e | e
        · exact qn e.2
        · exact pn e.1
      exact lt_of_le_of_ne (not_lt.mp (fun h =>
        miss (mem_insert_of_mem (mem_close.mpr ⟨qs, ne, h⟩)))) dd.symm
    have other (q : Point) (hq : q ∈ A) : sq q 0 < sq q p := by
      rw [swap q p]
      exact (far q (le (asub hq))).trans_lt (sep q (asub hq))
    refine ⟨insert p A, insert_subset hp (asub.trans le), ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · intro x hx
        rcases mem_insert.mp hx with rfl | h
        · exact pn
        · exact ha.1 _ h
      · intro x hx y hy e
        rcases mem_insert.mp hx with rfl | xa <;> rcases mem_insert.mp hy with rfl | ya
        · contradiction
        · exact sep y (asub ya)
        · exact other x xa
        · exact ha.2 x xa y ya e
    · rw [card_insert_of_notMem (fun h => pu (asub h))]
      have h : T ⊆ U ∪ insert p (closer S p) := by
        intro x hx
        by_cases e : x ∈ insert p (closer S p)
        · exact mem_union_right _ e
        · exact mem_union_left _ (mem_sdiff.mpr ⟨hx, e⟩)
      have := (card_le_card h).trans (card_union_le _ _)
      have := card_insert_le p (closer S p)
      omega

private def dot (p q : Point) : ℝ := p.1 * q.1 + p.2 * q.2
private def det (p q : Point) : ℝ := p.1 * q.2 - p.2 * q.1

private lemma norm_id (p q : Point) :
    sq p 0 * sq q 0 = dot p q ^ 2 + det p q ^ 2 := by
  simp only [sq, dot, det, Prod.fst_zero, Prod.snd_zero]
  ring

private lemma pos_sq (h : p ≠ 0) : 0 < sq p 0 := by
  simp only [sq, Prod.fst_zero, Prod.snd_zero, sub_zero]
  by_cases e : p.1 = 0
  · have n : p.2 ≠ 0 := fun f => h (Prod.ext e f)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero n)
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero e) (sq_nonneg _)

private noncomputable def root : ℝ := Real.sqrt 3
private lemma rpos : 0 < root := Real.sqrt_pos.mpr (by norm_num)
private lemma rsq : root ^ 2 = 3 := Real.sq_sqrt (by norm_num)

/-- Chosen directions differ by more than sixty degrees. -/
private lemma apart (h : Packed T) (hp : p ∈ T) (hq : q ∈ T) (ne : p ≠ q) :
    root * dot p q < |det p q| := by
  have a := h.2 p hp q hq ne
  have b := h.2 q hq p hp ne.symm
  rw [swap q p] at b
  have e : sq p q = sq p 0 + sq q 0 - 2 * dot p q := by
    simp only [sq, dot, Prod.fst_zero, Prod.snd_zero]
    ring
  rcases lt_or_ge (dot p q) 0 with d | d
  · exact (mul_neg_of_pos_of_neg rpos d).trans_le (abs_nonneg _)
  have lt : 2 * dot p q * (2 * dot p q) < sq p 0 * sq q 0 := by
    calc
      _ ≤ sq p 0 * (2 * dot p q) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ < _ := mul_lt_mul_of_pos_left (by linarith) (pos_sq (h.1 p hp))
  rw [norm_id] at lt
  have r : (root * dot p q) ^ 2 < |det p q| ^ 2 := by
    rw [mul_pow, rsq, sq_abs]
    nlinarith
  nlinarith [abs_nonneg (det p q)]

-- Points in the same one of the two upper sectors make an angle of at most 60°.
private lemma upperSector {u v w z : ℝ} (hv : 0 ≤ v) (hz : 0 ≤ z)
    (hu : root * u ≤ v) (same : -root * u ≤ v ↔ -root * w ≤ z) :
    u * z - v * w ≤ root * (u * w + v * z) := by
  by_cases left : -root * u ≤ v
  · have p := mul_nonneg (show 0 ≤ root * u + v by linarith)
      (show 0 ≤ root * w + z by linarith [same.mp left])
    have q := mul_nonneg hz (sub_nonneg.mpr hu)
    apply le_of_mul_le_mul_left _ rpos
    have e : root ^ 2 * v * z = 3 * v * z := by rw [rsq]
    linarith only [p, q, e]
  · have right := mt same.mpr left
    have u' : u ≤ 0 := by
      apply le_of_mul_le_mul_left _ rpos
      linarith
    have w' : w ≤ 0 := by
      apply le_of_mul_le_mul_left _ rpos
      linarith
    have p := mul_nonneg (neg_nonneg.mpr w') (sub_nonneg.mpr (not_le.mp left).le)
    linarith only [p, mul_nonneg rpos.le (mul_nonneg hv hz), mul_nonpos_of_nonpos_of_nonneg u' hz]

private noncomputable def sector (u v : ℝ) : Bool × Bool :=
  (decide (0 ≤ v), decide (-root * u ≤ |v|))

private lemma sameSector {u v w z : ℝ} (hu : root * u < |v|) (hw : root * w < |z|)
    (same : sector u v = sector w z) :
    |u * z - v * w| ≤ root * (u * w + v * z) := by
  simp only [sector, Prod.mk.injEq, decide_eq_decide] at same
  have p := upperSector (abs_nonneg _) (abs_nonneg _) hu.le same.2
  have q := upperSector (abs_nonneg _) (abs_nonneg _) hw.le same.2.symm
  rcases le_or_gt 0 v with e | e
  · rw [abs_of_nonneg e, abs_of_nonneg (same.1.mp e)] at p q
    rw [abs_le]
    constructor <;> linarith
  · have z' := lt_of_not_ge (mt same.1.mpr e.not_ge)
    rw [abs_of_neg e, abs_of_neg z'] at p q
    rw [abs_le]
    constructor <;> linarith

private lemma packingBound (h : Packed T) : T.card ≤ 5 := by
  classical
  rcases T.eq_empty_or_nonempty with e | ht
  · simp [e]
  obtain ⟨a, ha⟩ := ht
  let label (p : Point) := sector (dot a p) (det a p)
  have size : (T.erase a).card ≤ (univ : Finset (Bool × Bool)).card := by
    refine card_le_card_of_injOn label (fun _ _ => mem_univ _) ?_
    intro p hp q hq eq
    obtain ⟨pa, hp⟩ := mem_erase.mp hp
    obtain ⟨qa, hq⟩ := mem_erase.mp hq
    by_contra ne
    have same := sameSector (apart h ha hp pa.symm) (apart h ha hq qa.symm) eq
    have d : dot a p * det a q - det a p * dot a q = sq a 0 * det p q := by
      simp only [dot, det, sq, Prod.fst_zero, Prod.snd_zero]
      ring
    have s : dot a p * dot a q + det a p * det a q = sq a 0 * dot p q := by
      simp only [dot, det, sq, Prod.fst_zero, Prod.snd_zero]
      ring
    have pos := pos_sq (h.1 a ha)
    rw [d, s, abs_mul, abs_of_pos pos, mul_left_comm root] at same
    exact (apart h hp hq ne).not_ge (le_of_mul_le_mul_left same pos)
  rw [card_univ, Fintype.card_prod, Fintype.card_bool] at size
  have := card_erase_add_one ha
  omega

private lemma upper (S : Finset Point) (reg : Distinct S) (zero : 0 ∈ S) :
    (visitors S).card ≤ 110 := by
  obtain ⟨A, _, h, size⟩ := selectFar reg zero (Subset.refl _)
  have := packingBound h
  omega

-- For the lower bound we choose the points successively, in prescribed boxes.
private def Near (a p : Point) : Prop :=
  a.1 < p.1 ∧ p.1 < a.1 + 1 ∧ a.2 < p.2 ∧ p.2 < a.2 + 1

private lemma avoid (F : Finset ℝ) (a b : ℝ) (h : a < b) :
    ∃ x, a < x ∧ x < b ∧ x ∉ F := by
  classical
  induction F using Finset.induction_on generalizing a with
  | empty =>
    obtain ⟨x, ax, xb⟩ := exists_between h
    exact ⟨x, ax, xb, notMem_empty _⟩
  | @insert c F _ ih =>
    rcases lt_or_ge c b with e | e
    · obtain ⟨x, hx, xb, miss⟩ := ih (max a c) (max_lt h e)
      obtain ⟨ax, cx⟩ := max_lt_iff.mp hx
      exact ⟨x, ax, xb, fun t => (mem_insert.mp t).elim cx.ne' miss⟩
    · obtain ⟨x, ax, xb, miss⟩ := ih a h
      exact ⟨x, ax, xb, fun t => (mem_insert.mp t).elim (xb.trans_le e).ne miss⟩

private lemma extend (reg : Distinct S) (p : Point)
    (new : ∀ a ∈ S, ∀ b ∈ S, sq p a = sq p b → a = b)
    (old : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, sq p a ≠ sq b c) : Distinct (insert p S) := by
  classical
  have form (a b : Point) (ha : a ∈ insert p S) (hb : b ∈ insert p S) (ne : a ≠ b) :
      (a ∈ S ∧ b ∈ S) ∨ (a = p ∧ b ∈ S) ∨ (b = p ∧ a ∈ S) := by
    simp only [mem_insert] at ha hb
    rcases ha with rfl | h <;> rcases hb with rfl | k <;> simp_all
  intro a ha b hb c hc d hd ab cd eq
  rcases form a b ha hb ab with ⟨aa, bb⟩ | ⟨rfl, bb⟩ | ⟨rfl, aa⟩ <;>
    rcases form c d hc hd cd with ⟨cc, dd⟩ | ⟨rfl, dd⟩ | ⟨rfl, cc⟩
  · exact reg a aa b bb c cc d dd ab cd eq
  · exact (old d dd a aa b bb eq.symm).elim
  · exact (old c cc a aa b bb ((swap _ _).trans eq.symm)).elim
  · exact (old b bb c cc d dd eq).elim
  · exact Or.inl ⟨rfl, new _ bb _ dd eq⟩
  · exact Or.inr ⟨rfl, new _ bb _ cc (eq.trans (swap _ _))⟩
  · exact (old a aa c cc d dd ((swap _ _).trans eq)).elim
  · exact Or.inr ⟨new _ aa _ dd ((swap _ _).trans eq), rfl⟩
  · exact Or.inl ⟨new _ aa _ cc (((swap _ _).trans eq).trans (swap _ _)), rfl⟩

private lemma place (reg : Distinct S) (c : Point) :
    ∃ p, Near c p ∧ p ∉ S ∧ Distinct (insert p S) := by
  classical
  let pairs := S ×ˢ S
  obtain ⟨y, hy, hy', badY⟩ := avoid (pairs.image fun t => (t.1.2 + t.2.2) / 2)
    c.2 (c.2 + 1) (by linarith)
  let bis (t : Point × Point) :=
    (t.1.1 ^ 2 - t.2.1 ^ 2 + (y - t.1.2) ^ 2 - (y - t.2.2) ^ 2) /
    (2 * (t.1.1 - t.2.1))
  let dx (t : Point × Point × Point) := Real.sqrt (sq t.2.1 t.2.2 - (y - t.1.2) ^ 2)
  let triples := S ×ˢ pairs
  obtain ⟨x, hx, hx', badX⟩ := avoid (pairs.image bis ∪
    (triples.image fun t => t.1.1 + dx t) ∪ (triples.image fun t => t.1.1 - dx t))
    c.1 (c.1 + 1) (by linarith)
  have miss (a : Point) (ha : a ∈ S) (b : Point) (hb : b ∈ S) : y ≠ (a.2 + b.2) / 2 :=
    fun e => badY (mem_image.mpr ⟨(a,b), mem_product.mpr ⟨ha,hb⟩, e.symm⟩)
  refine ⟨(x,y), ⟨hx, hx', hy, hy'⟩, fun e => miss _ e _ e (by dsimp; ring),
    extend reg _ ?_ ?_⟩
  · intro a ha b hb eq
    simp only [sq] at eq
    by_cases h : a.1 = b.1
    · rw [h] at eq
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (add_left_cancel eq) with v | v
      · exact Prod.ext h (by linarith)
      · exact (miss a ha b hb (by linarith)).elim
    exfalso
    apply badX
    apply mem_union_left
    apply mem_union_left
    refine mem_image.mpr ⟨(a,b), mem_product.mpr ⟨ha,hb⟩, ?_⟩
    dsimp [bis]
    rw [div_eq_iff (mul_ne_zero two_ne_zero (sub_ne_zero.mpr h))]
    linarith
  · intro a ha b hb d hd eq
    have abc : (a,b,d) ∈ triples := mem_product.mpr ⟨ha, mem_product.mpr ⟨hb,hd⟩⟩
    have dist : dx (a,b,d) = |x - a.1| := by
      dsimp [dx]
      rw [← eq]
      simp only [sq, add_sub_cancel_right, Real.sqrt_sq_eq_abs]
    apply badX
    rcases le_or_gt a.1 x with le | lt
    · rw [abs_of_nonneg (sub_nonneg.mpr le)] at dist
      exact mem_union_left _ (mem_union_right _ (mem_image.mpr
        ⟨(a,b,d), abc, by dsimp only; linarith⟩))
    · rw [abs_of_neg (sub_neg.mpr lt)] at dist
      exact mem_union_right _ (mem_image.mpr ⟨(a,b,d), abc, by dsimp only; linarith⟩)

private lemma fill (reg : Distinct S) (c : Point) (n : ℕ) :
    ∃ T : Finset Point, T.card = n ∧ (∀ p ∈ T, Near c p) ∧ Distinct (S ∪ T) := by
  classical
  induction n with
  | zero => exact ⟨∅, by simp, by simp, by simpa⟩
  | succ n ih =>
    obtain ⟨T, size, inside, ok⟩ := ih
    obtain ⟨p, box, miss, fresh⟩ := place ok c
    have ne : p ∉ T := fun h => miss (mem_union_right _ h)
    refine ⟨insert p T, by rw [card_insert_of_notMem ne, size], ?_, ?_⟩
    · intro q hq
      rcases mem_insert.mp hq with rfl | h
      · exact box
      · exact inside q h
    · simpa only [union_insert] using fresh

private noncomputable def center (i : Fin 6) : Point :=
  ![(0,100), (95,31), (59,-81), (-59,-81), (-95,31), (500,500)] i

private def size (i : Fin 6) := if i = 5 then 1904 else 22

private lemma makeBoxes (U : Finset (Fin 6)) :
    ∃ F : Fin 6 → Finset Point, (∀ i ∈ U, (F i).card = size i ∧
      ∀ p ∈ F i, Near (center i) p) ∧ Distinct (insert 0 (U.biUnion F)) := by
  classical
  induction U using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => ∅, by simp, ?_⟩
    simp [Distinct]
  | @insert i U miss ih =>
    obtain ⟨F, ok, reg⟩ := ih
    obtain ⟨T, card, near, reg'⟩ := fill reg (center i) (size i)
    let G := Function.update F i T
    have gi : G i = T := Function.update_self ..
    have gj (j : Fin 6) (h : j ∈ U) : G j = F j :=
      Function.update_of_ne (show j ≠ i from fun e => miss (e ▸ h)) ..
    refine ⟨G, ?_, ?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl | h
      · rw [gi]
        exact ⟨card, near⟩
      · rw [gj _ h]
        exact ok j h
    · have eq : U.biUnion G = U.biUnion F := by
        ext p
        simp only [mem_biUnion]
        exact ⟨fun ⟨j, hj, e⟩ => ⟨j, hj, by rwa [gj _ hj] at e⟩,
          fun ⟨j, hj, e⟩ => ⟨j, hj, by rwa [gj _ hj]⟩⟩
      rw [biUnion_insert, gi, eq, union_comm]
      simpa only [insert_union] using reg'

private lemma farCenters (i j : Fin 6) (h : i ≠ j) : 13000 ≤ sq (center i) (center j) := by
  fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | norm_num [center, sq]

private lemma centerSize (i : Fin 6) :
    9000 ≤ sq (center i) 0 ∧ (i ≠ 5 → sq (center i) 0 ≤ 10100) := by
  fin_cases i <;> norm_num [center, sq]

-- Bounding the change in a squared distance within two unit boxes.
private lemma adjust {x y : ℝ} (lo : -1 ≤ x - y) (hi : x - y ≤ 1) :
    10 * x ^ 2 ≤ 11 * y ^ 2 + 110 := by
  have h : (x - y) ^ 2 ≤ 1 := by nlinarith
  nlinarith only [sq_nonneg (10 * x - 11 * y), h]

private lemma away {i : Fin 6} (h : Near (center i) p) : p ≠ 0 := by
  rintro rfl
  have lo := (centerSize i).1
  simp only [Near, Prod.fst_zero, Prod.snd_zero] at h
  simp only [sq, sub_zero, Prod.fst_zero, Prod.snd_zero] at lo
  have x : (center i).1 ^ 2 ≤ 1 := by nlinarith [h.1, h.2.1]
  have y : (center i).2 ^ 2 ≤ 1 := by nlinarith [h.2.2.1, h.2.2.2]
  linarith

private lemma apartBoxes {i j : Fin 6} (e : i ≠ j)
    (hp : Near (center i) p) (hq : Near (center j) q) : 11500 < sq p q := by
  have se := farCenters i j e
  unfold Near at hp hq
  have x := adjust (x := (center i).1 - (center j).1) (y := p.1 - q.1)
    (by linarith) (by linarith)
  have y := adjust (x := (center i).2 - (center j).2) (y := p.2 - q.2)
    (by linarith) (by linarith)
  unfold sq at se ⊢
  linarith

private lemma closeOrigin {i : Fin 6} (e : i ≠ 5) (hp : Near (center i) p) :
    sq p 0 < 11500 := by
  have sm := (centerSize i).2 e
  unfold Near at hp
  have x := adjust (x := p.1) (y := (center i).1) (by linarith) (by linarith)
  have y := adjust (x := p.2) (y := (center i).2) (by linarith) (by linarith)
  simp only [sq, sub_zero, Prod.fst_zero, Prod.snd_zero] at sm ⊢
  linarith

private lemma construction :
    ∃ S : Finset Point, S.card = 2015 ∧ 0 ∈ S ∧ Distinct S ∧ 110 ≤ (visitors S).card := by
  classical
  obtain ⟨F, data, reg⟩ := makeBoxes univ
  have card (i : Fin 6) : (F i).card = size i := (data i (mem_univ _)).1
  have near (i : Fin 6) (p : Point) (hp : p ∈ F i) : Near (center i) p :=
    (data i (mem_univ _)).2 p hp
  have count (U : Finset (Fin 6)) : (U.biUnion F).card = ∑ i ∈ U, size i := by
    have dis : (↑U : Set (Fin 6)).PairwiseDisjoint F := by
      intro i _ j _ ne
      apply disjoint_left.mpr
      intro p hi hj
      have h := apartBoxes ne (near i p hi) (near j p hj)
      norm_num [sq] at h
    rw [card_biUnion dis]
    exact sum_congr rfl (fun i _ => card i)
  let S := insert (0 : Point) (univ.biUnion F)
  have fresh : (0 : Point) ∉ univ.biUnion F := by
    intro h
    obtain ⟨i, _, hp⟩ := mem_biUnion.mp h
    exact away (near i 0 hp) rfl
  have n : (univ.biUnion F).card = 2014 := by
    rw [count]
    norm_num [Fin.sum_univ_succ, size]
  let U := (univ : Finset (Fin 6)).erase 5
  have k : (U.biUnion F).card = 110 := by
    have h := sum_erase_add (univ : Finset (Fin 6)) size (mem_univ 5)
    rw [count] at n ⊢
    unfold U
    rw [h.symm] at n
    have : size 5 = 1904 := by simp [size]
    omega
  refine ⟨S, by unfold S; rw [card_insert_of_notMem fresh, n], mem_insert_self .., reg, ?_⟩
  rw [← k]
  apply card_le_card
  intro p hp
  obtain ⟨i, hi, pi⟩ := mem_biUnion.mp hp
  have ip := (mem_erase.mp hi).1
  have box := near i p pi
  have ps : p ∈ S :=
    mem_insert_of_mem (mem_biUnion.mpr ⟨i, mem_univ _, pi⟩)
  refine mem_vis.mpr ⟨ps, away box, ?_⟩
  have sub : closer S p ⊆ (F i).erase p := by
    intro q hq
    obtain ⟨qs, qp, lt⟩ := mem_close.mp hq
    refine mem_erase.mpr ⟨qp, ?_⟩
    rcases mem_insert.mp qs with rfl | mem
    · exact (lt_irrefl _ lt).elim
    obtain ⟨j, _, qj⟩ := mem_biUnion.mp mem
    by_cases ij : i = j
    · exact ij.symm ▸ qj
    · exact (lt_asymm (lt.trans (closeOrigin ip box)) (apartBoxes ij box (near j q qj))).elim
  have bound := card_le_card sub
  rw [card_erase_of_mem pi, card] at bound
  simp [size, ip] at bound
  omega

/-- Among 2015 points, at most 110 can have the origin among their 22 neighbours.
The maximum is attained with all pairwise distances distinct. -/
public theorem solution :
    (∀ S : Finset Point, S.card = 2015 → 0 ∈ S → Distinct S → (visitors S).card ≤ 110) ∧
    ∃ S : Finset Point, S.card = 2015 ∧ 0 ∈ S ∧ Distinct S ∧ (visitors S).card = 110 := by
  obtain ⟨S, n, zero, reg, lower⟩ := construction
  exact ⟨fun T _ h r => upper T r h, S, n, zero, reg, le_antisymm (upper S reg zero) lower⟩

end Bariz.Turkey.TST2015.P2
