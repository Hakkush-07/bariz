module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Fintype.Card
public import Mathlib.Logic.Function.Basic

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# Turkey Team Selection Test 2023, Problem 8

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3042064p27391543)

## Restatement

Aslı and Zehra take turns replacing one star in the equation
$$
\star\frac{1}{x-1}\star\frac{1}{x-2}\star\frac{1}{x-4}
\ldots\star\frac{1}{x-2^{2023}}=0
$$
by $+$ or $-$. Aslı moves first. What is the largest number of distinct
real solutions she can guarantee once all the stars have been replaced?

## Solution

**Answer.** $1011$.

Number the positions from $0$ to $2023$ and write $s_i$ for the sign
at $2^i$. Whenever
$s_i=s_{i+1}$, the sum tends to opposite infinities at the ends of
$(2^i,2^{i+1})$, so by continuity this interval contains a root.
Aslı puts $+$ at position $0$. On each of her remaining $1011$ turns
she fills the leftmost blank by copying the sign immediately to its left.
Each move gives a new pair of equal neighbours.

Zehra pairs the two ends and then pairs positions $1,2$ and $3,4$ and so on
up to $2021,2022$. She fills the mate of each position Aslı chooses, using
equal signs at the ends and opposite signs in every other pair. There are
at least $1011$ changes of sign, hence at least $1012$, since the first and
last signs coincide. Thus there are at most $1011$ equal neighbouring pairs.

It remains to rule out extra roots for Zehra's strategy. Read the signs
from either end. After the first sign the next $2022$ signs come in
opposite pairs. Thus for any initial stretch of $2k+1\le2023$ terms with
$0\le w_0\le\cdots\le w_{2k}$, the absolute value of the weighted sum of
these signs is at most $w_0+(w_2-w_1)+\cdots+(w_{2k}-w_{2k-1})\le w_{2k}$.
For an even number of terms we may bound the sum by twice the last weight.
In particular, outside the extreme poles, the nearest term exceeds the sum
of all the others in absolute value, by the odd case.

For $a=2^i$ and $a<x<2a$, write
$$u=\frac1{x-a},\quad v=\frac1{2a-x},\quad
L=\frac1{x-a/2},\quad R=\frac1{4a-x}.$$
Read the terms to the left of $a$ from left to right, and those to the
right of $2a$ from right to left. Their absolute values increase and
are bounded by $L,R$, respectively. Thus the absolute values of the two
outer sums are at most $2L,2R$.

We have $u>L$, $u>2R$ and $v>2R$. If $x\le3a/2$ then $u\ge2L$,
while if $x\ge3a/2$ then $v\ge2L$. Hence $u+v>2L+2R$.
If the two signs differ, the two central terms reinforce each other and
there is no root.

Finally, suppose the signs agree and there are two roots $x\ne y$ in this
gap. Subtracting the equations and dividing by $y-x$ gives
$$\sum_{j=0}^{2023}\frac{s_j}{(x-2^j)(y-2^j)}=0.$$
The new weights are products of the old absolute values at $x$ and $y$,
so they increase in the same order on each side. The outer sums are
now bounded in absolute value by $2L_xL_y$ and $2R_xR_y$.
If $u_x\ge2L_x$ or $u_y\ge2L_y$, then $u_xu_y>2L_xL_y$ and
$v_xv_y>2R_xR_y$. Otherwise $v_xv_y>2L_xL_y$ and $u_xu_y>2R_xR_y$.
Again the two central terms dominate, a contradiction. $\square$
-/

namespace Bariz.Turkey.TST2023.P8

open Finset Function

@[expose] public def Signs (s : ℕ → ℝ) : Prop :=
  ∀ i < 2024, s i = 1 ∨ s i = -1

@[expose] public noncomputable def agreements (s : ℕ → ℝ) :=
  (range 2023).filter fun i => s i = s (i + 1)

@[expose] public def Paired (s : ℕ → ℝ) : Prop :=
  s 0 = s 2023 ∧ ∀ i < 1011, s (2 * i + 1) = -s (2 * i + 2)

/-- A blank is represented by zero. -/
@[expose] public noncomputable def blanks (s : ℕ → ℝ) :=
  (range 2024).filter fun i => s i = 0

/-- One round consists of Aslı's move followed by Zehra's reply. -/
@[expose] public def Wins (W : (ℕ → ℝ) → Prop) : ℕ → (ℕ → ℝ) → Prop
  | 0, s => W s
  | r + 1, s => ∃ i ∈ blanks s, ∃ v : ℝ, (v = 1 ∨ v = -1) ∧
      ∀ j ∈ blanks (update s i v), ∀ w : ℝ, (w = 1 ∨ w = -1) →
        Wins W r (update (update s i v) j w)

@[expose] public def Forces (W : (ℕ → ℝ) → Prop) : Prop := Wins W 1012 (fun _ => 0)

private def Position (s : ℕ → ℝ) (k : ℕ) : Prop :=
  (blanks s).card = k ∧ ∀ i < 2024, s i ≠ 0 → s i = 1 ∨ s i = -1

private lemma empty_position : Position (fun _ => 0) 2024 := by
  simp [Position, blanks]

private lemma Position.play {s : ℕ → ℝ} {i k : ℕ} {v : ℝ} (p : Position s (k + 1))
    (hi : i ∈ blanks s) (hv : v = 1 ∨ v = -1) : Position (update s i v) k := by
  have h : v ≠ 0 := by rcases hv with rfl | rfl <;> norm_num
  constructor
  · have : blanks (update s i v) = (blanks s).erase i := by
      ext j
      by_cases hj : j = i
      · simp [blanks, hj, h]
      · simp [blanks, hj]
    rw [this, card_erase_of_mem hi, p.1, Nat.add_sub_cancel]
  · intro j hj
    by_cases he : j = i
    · rw [he, update_self]; exact fun _ => hv
    · rw [update_of_ne he]; exact p.2 j hj

private lemma Position.done {s : ℕ → ℝ} (p : Position s 0) : Signs s := by
  intro i hi
  apply p.2 i hi
  intro h
  have : i ∈ blanks s := mem_filter.mpr ⟨mem_range.mpr hi, h⟩
  rw [card_eq_zero.mp p.1] at this
  exact notMem_empty i this

/-- Only count adjacencies where both stars have already been filled. -/
private noncomputable def fixed (s : ℕ → ℝ) :=
  (range 2023).filter fun i => s i ≠ 0 ∧ s i = s (i + 1)

private lemma fixed_mono {s : ℕ → ℝ} {i : ℕ} (hi : i ∈ blanks s) (v : ℝ) :
    fixed s ⊆ fixed (update s i v) := by
  intro j hj
  obtain ⟨r, nz, eq⟩ := mem_filter.mp hj
  have h := (mem_filter.mp hi).2
  have ne : j ≠ i := fun e => nz (e.symm ▸ h)
  have ne' : j + 1 ≠ i := fun e => nz (eq.trans (e.symm ▸ h))
  exact mem_filter.mpr ⟨r, by rw [update_of_ne ne, update_of_ne ne']; exact ⟨nz, eq⟩⟩

/-- After the opening move, copy the sign immediately before the first blank. -/
private lemma copy_strategy (W : (ℕ → ℝ) → Prop)
    (h : ∀ s, Signs s → 1011 ≤ (agreements s).card → W s)
    (k : ℕ) (s : ℕ → ℝ) (p : Position s (2 * k)) (start : s 0 ≠ 0)
    (score : 1011 ≤ (fixed s).card + k) : Wins W k s := by
  induction k generalizing s with
  | zero =>
    have sub : fixed s ⊆ agreements s := fun i hi =>
      mem_filter.mpr ⟨(mem_filter.mp hi).1, (mem_filter.mp hi).2.2⟩
    rw [Nat.add_zero] at score
    exact h s p.done (score.trans (card_le_card sub))
  | succ k ih =>
    have ne : (blanks s).Nonempty := card_pos.mp (by rw [p.1]; omega)
    let i := (blanks s).min' ne
    have hi : i ∈ blanks s := min'_mem _ _
    obtain ⟨bound, zero⟩ := mem_filter.mp hi
    have top := mem_range.mp bound
    have pos : i ≠ 0 := fun e => start (e ▸ zero)
    have prev : s (i - 1) ≠ 0 := by
      intro hz
      have hmin : i ≤ i - 1 :=
        min'_le _ _ (mem_filter.mpr ⟨mem_range.mpr (by omega), hz⟩)
      omega
    let t := update s i (s (i - 1))
    have hv := p.2 (i - 1) (by omega) prev
    have pt : Position t (2 * k + 1) := p.play hi hv
    have more : fixed s ⊂ fixed t := by
      apply (ssubset_iff_of_subset (fixed_mono hi _)).mpr
      refine ⟨i - 1, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩, ?_⟩
      · rw [show i - 1 + 1 = i by omega, update_self,
          update_of_ne (show i - 1 ≠ i by omega)]
        exact ⟨prev, rfl⟩
      · intro hbad
        have e := (mem_filter.mp hbad).2.2
        rw [show i - 1 + 1 = i by omega, zero] at e
        exact prev e
    refine ⟨i, hi, s (i - 1), hv, ?_⟩
    intro j hj w hw
    change j ∈ blanks t at hj
    apply ih _ (pt.play hj hw)
    · have ht : t 0 ≠ 0 := by unfold t; rw [update_of_ne (Ne.symm pos)]; exact start
      have hj0 : 0 ≠ j := fun e => ht (e.symm ▸ (mem_filter.mp hj).2)
      rw [update_of_ne hj0]
      exact ht
    · have inc := card_lt_card more
      have keep := card_le_card (fixed_mono hj w)
      omega

lemma game_lower (W : (ℕ → ℝ) → Prop)
    (h : ∀ s, Signs s → 1011 ≤ (agreements s).card → W s) : Forces W := by
  let s := update (fun _ : ℕ => (0 : ℝ)) 0 1
  have blank : 0 ∈ blanks (fun _ => 0) := by simp [blanks]
  have pos : Position s 2023 := empty_position.play blank (Or.inl rfl)
  refine ⟨0, blank, 1, Or.inl rfl, ?_⟩
  intro j hj w hw
  apply copy_strategy W h 1011 _ (pos.play hj hw)
  · have hs : s 0 ≠ 0 := by simp [s]
    have hj0 : 0 ≠ j := fun e => hs (e.symm ▸ (mem_filter.mp hj).2)
    rwa [update_of_ne hj0]
  · omega

/-- In a paired board, agreements can only occur at even indices. If every
one did, the 1011 sign reversals would force opposite endpoints. -/
private lemma few_agreements {s : ℕ → ℝ} (hs : Signs s) (hp : Paired s) :
    (agreements s).card ≤ 1011 := by
  let even := (range 1012).image (fun i => 2 * i)
  have sub : agreements s ⊆ even := by
    intro j hj
    obtain ⟨r, e⟩ := mem_filter.mp hj
    have hi := mem_range.mp r
    by_cases h : j % 2 = 0
    · exact mem_image.mpr ⟨j / 2, mem_range.mpr (by omega), by omega⟩
    · have flip := hp.2 (j / 2) (by omega)
      rw [show 2 * (j / 2) + 2 = j + 1 by omega,
        show 2 * (j / 2) + 1 = j by omega] at flip
      rcases hs j (by omega) with h | h <;> exfalso <;> linarith
  by_contra! h
  have size : even.card ≤ 1012 := card_image_le.trans_eq (card_range _)
  have all := eq_of_subset_of_card_le sub (show even.card ≤ (agreements s).card by omega)
  have agree (i : ℕ) (hi : i < 1012) : s (2 * i) = s (2 * i + 1) := by
    have mem : 2 * i ∈ even := mem_image_of_mem _ (mem_range.mpr hi)
    rw [← all] at mem
    exact (mem_filter.mp mem).2
  have alternate (i : ℕ) (hi : i < 1012) :
      s (2 * i + 1) = if i % 2 = 0 then s 0 else -s 0 := by
    induction i with
    | zero => exact (agree 0 hi).symm
    | succ i ih =>
      rw [← agree _ hi, show 2 * (i + 1) = 2 * i + 2 by omega,
        ← neg_eq_iff_eq_neg.mpr (hp.2 i (by omega)), ih (by omega)]
      split_ifs <;> first | omega | simp
  have last : s 2023 = -s 0 := alternate 1011 (by decide)
  have ends := hp.1
  rcases hs 0 (by decide) with h | h <;> linarith

/-- Zehra pairs the endpoints and pairs adjacent interior positions. -/
private def partner (i : ℕ) :=
  if i = 0 then 2023 else if i = 2023 then 0 else if i % 2 = 0 then i - 1 else i + 1

private def response (i : ℕ) (v : ℝ) :=
  if i = 0 ∨ i = 2023 then v else -v

private lemma partner_facts {i : ℕ} (hi : i < 2024) :
    partner i < 2024 ∧ partner i ≠ i ∧ partner (partner i) = i := by
  unfold partner
  split_ifs <;> first | contradiction | omega

private lemma response_twice {i : ℕ} (hi : i < 2024) (v : ℝ) :
    response (partner i) (response i v) = v := by
  unfold response partner
  split_ifs <;> first | omega | simp | simp_all

private def Balanced (s : ℕ → ℝ) : Prop :=
  ∀ i < 2024, s (partner i) = response i (s i)

private lemma Balanced.play {s : ℕ → ℝ} {i : ℕ} (h : Balanced s) (hi : i < 2024) (v : ℝ) :
    Balanced (update (update s i v) (partner i) (response i v)) := by
  obtain ⟨_, ne, inv⟩ := partner_facts hi
  intro j hj
  by_cases same : j = i
  · subst j
    rw [update_self, update_of_ne ne.symm, update_self]
  by_cases other : j = partner i
  · subst j
    rw [inv, update_of_ne ne.symm, update_self, update_self, response_twice hi]
  have inv' := (partner_facts hj).2.2
  have away : partner j ≠ i := fun e => other (by rw [← e, inv'])
  have diff : partner j ≠ partner i := fun e => same (by rw [← inv', e, inv])
  rw [update_of_ne diff, update_of_ne away, update_of_ne other, update_of_ne same, h j hj]

private lemma Balanced.paired {s : ℕ → ℝ} (h : Balanced s) : Paired s := by
  constructor
  · exact (h 0 (by decide)).symm
  · intro i hi
    have e := h (2 * i + 1) (by omega)
    rw [show partner (2 * i + 1) = 2 * i + 2 by
      unfold partner; split_ifs <;> first | contradiction | omega,
      show response (2 * i + 1) (s (2 * i + 1)) = -s (2 * i + 1) by
        unfold response; split <;> first | omega | rfl] at e
    rw [e, neg_neg]

private lemma reply_strategy (W : (ℕ → ℝ) → Prop)
    (h : ∀ s, Signs s → Paired s → (agreements s).card ≤ 1011 → ¬ W s)
    (k : ℕ) (s : ℕ → ℝ) (p : Position s (2 * k)) (b : Balanced s) :
    ¬ Wins W k s := by
  induction k generalizing s with
  | zero => exact h s p.done b.paired (few_agreements p.done b.paired)
  | succ k ih =>
    rintro ⟨i, hi, v, hv, next⟩
    obtain ⟨bound, hz⟩ := mem_filter.mp hi
    have top := mem_range.mp bound
    obtain ⟨small, ne, _⟩ := partner_facts top
    have blank : partner i ∈ blanks (update s i v) := by
      apply mem_filter.mpr
      refine ⟨mem_range.mpr small, ?_⟩
      rw [update_of_ne ne, b i top, hz]
      simp [response]
    have sign : response i v = 1 ∨ response i v = -1 := by
      rcases hv with rfl | rfl <;> unfold response <;> split <;> simp
    have p' : Position (update s i v) (2 * k + 1) := p.play hi hv
    exact ih _ (p'.play blank sign) (b.play top v) (next _ blank _ sign)

lemma game_upper (W : (ℕ → ℝ) → Prop)
    (h : ∀ s, Signs s → Paired s → (agreements s).card ≤ 1011 → ¬ W s) :
    ¬ Forces W :=
  reply_strategy W h 1012 _ empty_position (by intro i _; simp [response])

/-! ### The rational equation -/

@[expose] public noncomputable def pole (i : ℕ) : ℝ := 2 ^ i

@[expose] public def Root (s : ℕ → ℝ) (x : ℝ) : Prop :=
  (∀ i < 2024, x ≠ pole i) ∧ ∑ j ∈ range 2024, s j / (x - pole j) = 0

@[expose] public def AtLeast (k : ℕ) (s : ℕ → ℝ) : Prop :=
  ∃ f : Fin k → ℝ, Function.Injective f ∧ ∀ i, Root s (f i)

variable {s w : ℕ → ℝ} {i n : ℕ}

lemma increasing : StrictMono pole := pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)

lemma unit (hs : Signs s) (hi : i < 2024) : |s i| = 1 := by
  rcases hs i hi with h | h <;> simp [h]

/-- Clear just the two endpoint denominators before using the intermediate value theorem. -/
lemma gap_root (hs : Signs s) (hi : i ∈ agreements s) :
    ∃ x ∈ Set.Ioo (pole i) (pole (i + 1)), Root s x := by
  obtain ⟨hi, eq⟩ := mem_filter.mp hi
  replace hi := mem_range.mp hi
  let a := pole i
  let b := pole (i + 1)
  have hab : a < b := increasing (Nat.lt_succ_self _)
  let S := ((range 2024).erase i).erase (i + 1)
  have away (j : ℕ) (hj : j ∈ S) (x : ℝ) (hx : x ∈ Set.Icc a b) : x - pole j ≠ 0 := by
    obtain ⟨hne, hj⟩ := mem_erase.mp hj
    obtain ⟨hne', _⟩ := mem_erase.mp hj
    rcases show j < i ∨ i + 1 < j by omega with h | h
    · exact sub_ne_zero.mpr ((increasing h).trans_le hx.1).ne'
    · exact sub_ne_zero.mpr (hx.2.trans_lt (increasing h)).ne
  let f (x : ℝ) := ∑ j ∈ S, s j / (x - pole j)
  have cf : ContinuousOn f (Set.Icc a b) := by
    apply continuousOn_finsetSum
    exact fun j hj => continuousOn_const.div (continuousOn_id.sub continuousOn_const) (away j hj)
  let g (x : ℝ) := x - b + (x - a) + (x - a) * (x - b) * (s i * f x)
  have cg : ContinuousOn g (Set.Icc a b) := by
    have c (z : ℝ) : ContinuousOn (fun x => x - z) (Set.Icc a b) :=
      continuousOn_id.sub continuousOn_const
    exact ((c b).add (c a)).add (((c a).mul (c b)).mul (continuousOn_const.mul cf))
  have ga : g a < 0 := by simpa [g] using sub_neg.mpr hab
  have gb : 0 < g b := by simpa [g] using sub_pos.mpr hab
  obtain ⟨x, hx, hxg⟩ := intermediate_value_Icc hab.le cg
    (show (0 : ℝ) ∈ Set.Icc (g a) (g b) from ⟨ga.le, gb.le⟩)
  have ax : a < x := hx.1.lt_of_ne (fun h => ga.ne (h ▸ hxg))
  have xb : x < b := hx.2.lt_of_ne (fun h => gb.ne' (h ▸ hxg))
  refine ⟨x, ⟨ax, xb⟩, ?_, ?_⟩
  · intro j _
    rcases le_or_gt j i with hj | hj
    · exact ((increasing.monotone hj).trans_lt ax).ne'
    · exact (xb.trans_le (increasing.monotone hj)).ne
  · rw [← add_sum_erase _ _ (show i ∈ range 2024 by simp; omega),
        ← add_sum_erase _ _ (show i + 1 ∈ (range 2024).erase i by simp; omega), ← eq]
    change s i / (x - a) + (s i / (x - b) + f x) = 0
    change x - b + (x - a) + (x - a) * (x - b) * (s i * f x) = 0 at hxg
    have na := sub_ne_zero.mpr ax.ne'
    have nb := sub_ne_zero.mpr xb.ne
    field_simp
    rcases hs i (by omega) with h | h <;> rw [h] at hxg ⊢ <;> linarith

lemma many_roots (hs : Signs s) (h : 1011 ≤ (agreements s).card) : AtLeast 1011 s := by
  choose f hf using fun i : ↥(agreements s) => gap_root hs i.property
  have sep {i j : ↥(agreements s)} (hij : i.val < j.val) : f i < f j :=
    (hf i).1.2.trans ((increasing.monotone hij).trans_lt (hf j).1.1)
  have inj : Function.Injective f := by
    intro i j eq
    exact Subtype.ext (le_antisymm (le_of_not_gt fun h => (sep h).ne' eq)
      (le_of_not_gt fun h => (sep h).ne eq))
  let e := (Fintype.equivFin ↥(agreements s)).symm
  have le : 1011 ≤ Fintype.card ↥(agreements s) := by rwa [Fintype.card_coe]
  exact ⟨f ∘ e ∘ Fin.castLE le, inj.comp (e.injective.comp (Fin.castLE_injective le)),
    fun _ => (hf _).2⟩

/-! ### What Zehra's pairs imply for weighted sums -/

def rev (f : ℕ → ℝ) (j : ℕ) := f (2023 - j)

lemma reverseSigns (hs : Signs s) : Signs (rev s) := fun _ _ => hs _ (by omega)

lemma reversePairs (hp : Paired s) : Paired (rev s) := by
  refine ⟨hp.1.symm, ?_⟩
  intro k hk
  have h := hp.2 (1010 - k) (by omega)
  unfold rev
  rw [show 2023 - (2 * k + 1) = 2 * (1010 - k) + 2 by omega,
      show 2023 - (2 * k + 2) = 2 * (1010 - k) + 1 by omega, h, neg_neg]

structure Ramp (w : ℕ → ℝ) (n : ℕ) : Prop where
  pos : ∀ j < n, 0 < w j
  mono : ∀ j k, j ≤ k → k < n → w j ≤ w k

lemma Ramp.mul {v : ℕ → ℝ} (a : Ramp w n) (b : Ramp v n) :
    Ramp (fun j => w j * v j) n where
  pos j hj := mul_pos (a.pos j hj) (b.pos j hj)
  mono j k jk hk := mul_le_mul (a.mono j k jk hk) (b.mono j k jk hk)
    (b.pos j (jk.trans_lt hk)).le (a.pos k hk).le

lemma odd_sum (hs : Signs s) (hp : Paired s) (hw : Ramp w n) (hn : n ≤ 2023)
    (k : ℕ) (hk : 2 * k < n) :
    |∑ j ∈ range (2 * k + 1), s j * w j| ≤ w (2 * k) := by
  induction k with
  | zero =>
    simp [abs_mul, unit hs (show 0 < 2024 by decide), abs_of_pos (hw.pos 0 hk)]
  | succ k ih =>
    have b := hw.mono (2 * k) (2 * k + 1) (by omega) (by omega)
    have c := hw.mono (2 * k + 1) (2 * k + 2) (by omega) (by omega)
    have pair : |s (2 * k + 1) * w (2 * k + 1) + s (2 * k + 2) * w (2 * k + 2)| =
        w (2 * k + 2) - w (2 * k + 1) := by
      rw [hp.2 k (by omega), neg_mul, neg_add_eq_sub, ← mul_sub, abs_mul,
        unit hs (by omega), one_mul, abs_of_nonneg (sub_nonneg.mpr c)]
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ _ (2 * k + 1), add_assoc]
    refine (abs_add_le _ _).trans ?_
    rw [pair]
    linarith [ih (by omega)]

lemma tail_sum (hs : Signs s) (hp : Paired s) (hw : Ramp w n) (hn : n ≤ 2023)
    {M : ℝ} (hm : 0 < M) (bound : ∀ j < n, w j ≤ M) :
    |∑ j ∈ range n, s j * w j| ≤ 2 * M := by
  rcases show n = 0 ∨ n = 2 * (n / 2) + 1 ∨ n = 2 * (n / 2 - 1) + 2 by omega with h | h | h
  · rw [h, range_zero, sum_empty, abs_zero]
    positivity
  · rw [h]
    exact (odd_sum hs hp hw hn _ (by omega)).trans
      ((bound _ (by omega)).trans (by linarith))
  · rw [h, sum_range_succ]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, unit hs (by omega), one_mul, abs_of_pos (hw.pos _ (by omega)), two_mul M]
    exact add_le_add ((odd_sum hs hp hw hn (n / 2 - 1) (by omega)).trans (bound _ (by omega)))
      (bound (2 * (n / 2 - 1) + 1) (by omega))

lemma split_sum (f : ℕ → ℝ) (hi : i < 2023) :
    ∑ j ∈ range 2024, f j =
    ∑ j ∈ range i, f j + f i + f (i + 1) + ∑ j ∈ range (2022 - i), rev f j := by
  have h := sum_range_add f (i + 2) (2022 - i)
  rw [show i + 2 + (2022 - i) = 2024 by omega, sum_range_succ _ (i + 1),
    sum_range_succ _ i,
    ← sum_range_reflect (fun j => f (i + 2 + j))] at h
  refine h.trans (congrArg ((∑ j ∈ range i, f j) + f i + f (i + 1) + ·) ?_)
  apply sum_congr rfl
  intro j hj
  replace hj := mem_range.mp hj
  exact congrArg f (by omega : i + 2 + (2022 - i - 1 - j) = 2023 - j)

/-- Bounds on the two groups of weights strictly outside the central pair. -/
structure Tails (w : ℕ → ℝ) (i : ℕ) (L R : ℝ) : Prop where
  left : Ramp w i
  right : Ramp (rev w) (2022 - i)
  lp : 0 < L
  rp : 0 < R
  lb : ∀ j < i, w j ≤ L
  rb : ∀ j < 2022 - i, rev w j ≤ R

lemma Tails.mul {v : ℕ → ℝ} {L R l r : ℝ} (a : Tails w i L R) (b : Tails v i l r) :
    Tails (fun j => w j * v j) i (L * l) (R * r) where
  left := a.left.mul b.left
  right := a.right.mul b.right
  lp := mul_pos a.lp b.lp
  rp := mul_pos a.rp b.rp
  lb j h := mul_le_mul (a.lb j h) (b.lb j h) (b.left.pos j h).le a.lp.le
  rb j h := mul_le_mul (a.rb j h) (b.rb j h) (b.right.pos j h).le a.rp.le

lemma dominates (hs : Signs s) (hp : Paired s) (hi : i < 2023)
    {L R t : ℝ} (hw : Tails w i L R) (ht : |t| = 1) (eq : s i = t * s (i + 1))
    (big : 2 * L + 2 * R < w i + w (i + 1)) (f : ℕ → ℝ)
    (left : ∀ j ≤ i, f j = s j * w j)
    (right : ∀ j, i < j → j < 2024 → f j = t * (s j * w j)) :
    ∑ j ∈ range 2024, f j ≠ 0 := by
  have a : |∑ j ∈ range i, f j| ≤ 2 * L := by
    rw [sum_congr rfl (fun j hj => left j (mem_range.mp hj).le)]
    exact tail_sum hs hp hw.left hi.le hw.lp hw.lb
  have b : |∑ j ∈ range (2022 - i), rev f j| ≤ 2 * R := by
    have e : ∑ j ∈ range (2022 - i), rev f j =
        t * ∑ j ∈ range (2022 - i), rev s j * rev w j := by
      rw [mul_sum]
      exact sum_congr rfl fun j hj => right _ (by have := mem_range.mp hj; omega) (by omega)
    rw [e, abs_mul, ht, one_mul]
    exact tail_sum (reverseSigns hs) (reversePairs hp) hw.right (by omega) hw.rp hw.rb
  have c : f i + f (i + 1) = s i * (w i + w (i + 1)) := by
    rw [left i le_rfl, right _ (by omega) (by omega), ← mul_assoc, ← eq, mul_add]
  intro h
  rw [split_sum f hi, add_assoc _ (f i), c] at h
  rcases hs i (by omega) with e | e <;> rw [e] at h <;>
    linarith [(abs_le.mp a).1, (abs_le.mp a).2, (abs_le.mp b).1, (abs_le.mp b).2]


/-! ### Locating and separating the roots -/

variable {x y : ℝ}

lemma pole_pos (i : ℕ) : 0 < pole i := by unfold pole; positivity

lemma step (i : ℕ) : pole (i + 1) = 2 * pole i := by
  unfold pole
  rw [pow_succ, mul_comm]

lemma exterior (hs : Signs s) (hp : Paired s)
    (hw : ∀ j < 2024, 0 < w j) (inc : ∀ j k, j < k → k < 2024 → w j < w k) :
    ∑ j ∈ range 2024, s j * w j ≠ 0 := by
  have ramp : Ramp w 2023 := by
    refine ⟨fun j hj => hw _ (by omega), ?_⟩
    intro j k le hk
    rcases le.eq_or_lt with rfl | h
    · exact le_rfl
    · exact (inc j k h (by omega)).le
  have a := odd_sum hs hp ramp le_rfl 1011 (by decide)
  rw [sum_range_succ _ 2023]
  intro eq
  have b := eq_neg_of_add_eq_zero_left eq
  change |∑ j ∈ range 2023, s j * w j| ≤ w 2022 at a
  rw [b, abs_neg, abs_mul, unit hs (by decide), one_mul, abs_of_pos (hw _ (by decide))] at a
  exact (inc 2022 2023 (by decide) (by decide)).not_ge a

lemma locate (hs : Signs s) (hp : Paired s) (hx : Root s x) :
    ∃ i < 2023, x ∈ Set.Ioo (pole i) (pole (i + 1)) := by
  have lower : pole 0 < x := by
    rcases (hx.1 0 (by decide)).lt_or_gt with h | h
    · exfalso
      let w (j : ℕ) := 1 / (pole (2023 - j) - x)
      have p (j : ℕ) : 0 < pole j - x := sub_pos.mpr
        (h.trans_le (increasing.monotone (Nat.zero_le _)))
      apply exterior (w := w) (reverseSigns hs) (reversePairs hp)
        (fun j _ => one_div_pos.mpr (p _))
        (fun j k hj hk => one_div_lt_one_div_of_lt (p _)
          (sub_lt_sub_right (increasing (by omega)) x))
      rw [← neg_eq_zero, ← sum_neg_distrib, ← hx.2,
        ← sum_range_reflect (fun j => s j / (x - pole j))]
      apply sum_congr rfl
      intro j _
      dsimp [rev, w]
      rw [mul_one_div, ← div_neg_eq_neg_div, neg_sub]
    · exact h
  have upper : x < pole 2023 := by
    rcases (hx.1 2023 (by decide)).lt_or_gt with h | h
    · exact h
    · exfalso
      have p (j : ℕ) (hj : j < 2024) : 0 < x - pole j := sub_pos.mpr
        ((increasing.monotone (show j ≤ 2023 by omega)).trans_lt h)
      apply exterior (w := fun j => 1 / (x - pole j)) hs hp
        (fun j hj => one_div_pos.mpr (p j hj))
        (fun j k hj hk => one_div_lt_one_div_of_lt (p _ hk) (sub_lt_sub_left (increasing hj) x))
      simpa only [mul_one_div] using hx.2
  have e : ∃ j, x < pole j := ⟨_, upper⟩
  have a := Nat.find_spec e
  have b := Nat.find_min' e upper
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find e ≠ 0 by
    intro eq
    rw [eq] at a
    exact lower.not_ge a.le)
  rw [hi] at a b
  have le := le_of_not_gt (Nat.find_min e (show i < Nat.find e by omega))
  exact ⟨i, by omega, le.lt_of_ne (hx.1 i (by omega)).symm, a⟩

noncomputable def weight (i : ℕ) (x : ℝ) (j : ℕ) :=
  if j ≤ i then 1 / (x - pole j) else 1 / (pole j - x)

noncomputable def leftEdge (i : ℕ) (x : ℝ) := 1 / (x - pole i / 2)

noncomputable def rightEdge (i : ℕ) (x : ℝ) := 1 / (4 * pole i - x)

lemma tail_bounds (hx : x ∈ Set.Ioo (pole i) (pole (i + 1))) :
    Tails (weight i x) i (leftEdge i x) (rightEdge i x) := by
  obtain ⟨a, b⟩ := hx
  rw [step] at b
  have pa := pole_pos i
  have lp : 0 < x - pole i / 2 := by linarith
  have rp : 0 < 4 * pole i - x := by linarith
  have left (j : ℕ) (hj : j < i) : pole j ≤ pole i / 2 := by
    have t := increasing.monotone (show j + 1 ≤ i by omega)
    rw [step] at t
    linarith
  have right (j : ℕ) (hj : j < 2022 - i) : 4 * pole i ≤ pole (2023 - j) := by
    have t := increasing.monotone (show i + 1 + 1 ≤ 2023 - j by omega)
    rw [step, step] at t
    linarith
  have e (j : ℕ) (hj : j < 2022 - i) :
      rev (weight i x) j = 1 / (pole (2023 - j) - x) := by
    exact ite_eq_right (by omega : ¬ 2023 - j ≤ i)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, one_div_pos.mpr lp, one_div_pos.mpr rp, ?_, ?_⟩
  · intro j hj
    rw [weight, ite_eq_left hj.le]
    exact one_div_pos.mpr (by linarith [left j hj])
  · intro j k jk hk
    rw [weight, ite_eq_left (jk.trans hk.le), weight, ite_eq_left hk.le]
    exact one_div_le_one_div_of_le (by linarith [left k hk])
      (sub_le_sub_left (increasing.monotone jk) x)
  · intro j hj
    rw [e j hj]
    exact one_div_pos.mpr (by linarith [right j hj])
  · intro j k jk hk
    rw [e j (jk.trans_lt hk), e k hk]
    exact one_div_le_one_div_of_le (by linarith [right k hk])
      (sub_le_sub_right (increasing.monotone (by omega)) x)
  · intro j hj
    rw [weight, ite_eq_left hj.le]
    exact one_div_le_one_div_of_le lp (sub_le_sub_left (left j hj) x)
  · intro j hj
    rw [e j hj]
    exact one_div_le_one_div_of_le rp (sub_le_sub_right (right j hj) x)

structure Central (u v L R : ℝ) : Prop where
  lp : 0 < L
  rp : 0 < R
  ul : L < u
  ur : 2 * R < u
  vr : 2 * R < v
  either : 2 * L ≤ u ∨ 2 * L ≤ v

lemma central (hx : x ∈ Set.Ioo (pole i) (pole (i + 1))) :
    Central (weight i x i) (weight i x (i + 1)) (leftEdge i x) (rightEdge i x) := by
  obtain ⟨a, b⟩ := hx
  rw [weight, ite_eq_left le_rfl, weight, ite_eq_right (by omega : ¬i + 1 ≤ i),
    leftEdge, rightEdge, step]
  rw [step] at b
  have pa := pole_pos i
  have lp : 0 < x - pole i / 2 := by linarith
  have lp' : 0 < 2 * x - pole i := by linarith
  have rp : 0 < 4 * pole i - x := by linarith
  have up := sub_pos.mpr a
  have vp := sub_pos.mpr b
  refine ⟨one_div_pos.mpr lp, one_div_pos.mpr rp,
    one_div_lt_one_div_of_lt up (by linarith), ?_, ?_, ?_⟩
  · field_simp
    linarith
  · field_simp
    linarith
  · rcases le_total (2 * x) (3 * pole i) with h | h
    · left
      field_simp
      linarith
    · right
      field_simp
      linarith

lemma Central.single {u v L R : ℝ} (a : Central u v L R) : 2 * L + 2 * R < u + v := by
  rcases a.either with h | h <;> linarith [a.ur, a.vr]

lemma Central.product {u v L R u' v' L' R' : ℝ}
    (a : Central u v L R) (b : Central u' v' L' R') :
    2 * (L * L') + 2 * (R * R') < u * u' + v * v' := by
  have mul {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 2 * a ≤ x) (hy : b < y) :
      2 * (a * b) < x * y := by
    rw [← mul_assoc]
    exact (mul_lt_mul_of_pos_left hy (by linarith : 0 < 2 * a)).trans_le
      (mul_le_mul_of_nonneg_right hx (hb.trans hy).le)
  have vv := mul a.rp b.rp a.vr.le (show R' < v' by linarith [b.rp, b.vr])
  rcases a.either with h | h
  · exact add_lt_add (mul a.lp b.lp h b.ul) vv
  rcases b.either with h' | h'
  · have t := mul b.lp a.lp h' a.ul
    rw [mul_comm L', mul_comm u'] at t
    exact add_lt_add t vv
  · rw [add_comm (u * u')]
    exact add_lt_add (mul a.lp b.lp h (by linarith [b.lp]))
      (mul a.rp b.rp a.ur.le (by linarith [b.rp, b.ur]))

lemma agree (hs : Signs s) (hp : Paired s) (hi : i < 2023)
    (hx : x ∈ Set.Ioo (pole i) (pole (i + 1))) (rx : Root s x) : s i = s (i + 1) := by
  by_contra h
  have e : s i = -1 * s (i + 1) := by
    rcases hs i (by omega) with a | a <;> rcases hs (i + 1) (by omega) with b | b <;>
      simp_all only [neg_mul, one_mul, neg_neg, not_true_eq_false]
  refine dominates hs hp hi (tail_bounds hx) (by simp : |(-1 : ℝ)| = 1)
    e (central hx).single (fun j => s j / (x - pole j)) ?_ ?_ rx.2
  · intro j hj
    rw [weight, ite_eq_left hj, mul_one_div]
  · intro j hj _
    rw [weight, ite_eq_right (not_le.mpr hj), mul_one_div, neg_one_mul,
      ← div_neg_eq_neg_div, neg_sub]

lemma unique (hs : Signs s) (hp : Paired s) (hi : i < 2023)
    (hx : x ∈ Set.Ioo (pole i) (pole (i + 1))) (rx : Root s x)
    (hy : y ∈ Set.Ioo (pole i) (pole (i + 1))) (ry : Root s y) : x = y := by
  by_contra h
  let f (j : ℕ) := s j * (weight i x j * weight i y j)
  have nz := dominates hs hp hi ((tail_bounds hx).mul (tail_bounds hy)) (abs_one (α := ℝ))
    (by rw [one_mul]; exact agree hs hp hi hx rx) ((central hx).product (central hy))
    f (fun _ _ => rfl) (fun _ _ _ => (one_mul _).symm)
  have eq : (∑ j ∈ range 2024, f j) * (y - x) =
      ∑ j ∈ range 2024, s j / (x - pole j) - ∑ j ∈ range 2024, s j / (y - pole j) := by
    rw [sum_mul, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j hj
    have px := sub_ne_zero.mpr (rx.1 j (mem_range.mp hj))
    have py := sub_ne_zero.mpr (ry.1 j (mem_range.mp hj))
    by_cases ji : j ≤ i
    · simp only [f, weight, ite_eq_left ji]
      field_simp
      ring
    · simp only [f, weight, ite_eq_right ji]
      rw [← neg_sub x, ← neg_sub y]
      field_simp
      ring
  rw [rx.2, ry.2, sub_zero] at eq
  exact (mul_ne_zero nz (sub_ne_zero.mpr (Ne.symm h))) eq

lemma few_roots (hs : Signs s) (hp : Paired s) {k : ℕ} (h : AtLeast k s) :
    k ≤ (agreements s).card := by
  obtain ⟨f, inj, hf⟩ := h
  choose g hg hg' using fun j => locate hs hp (hf j)
  let E (j : Fin k) : ↥(agreements s) :=
    ⟨g j, mem_filter.mpr ⟨mem_range.mpr (hg j), agree hs hp (hg j) (hg' j) (hf j)⟩⟩
  have ei : Function.Injective E := by
    intro j l eq
    have e : g j = g l := congrArg Subtype.val eq
    exact inj (unique hs hp (hg j) (hg' j) (hf j) (e.symm ▸ hg' l) (hf l))
  simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_le_of_injective E ei

public theorem solution : IsGreatest {k : ℕ | Forces (AtLeast k)} 1011 := by
  refine ⟨game_lower _ (fun _ => many_roots), ?_⟩
  intro k hk
  by_contra! h
  exact game_upper (AtLeast k) (fun _ hs hp bound roots =>
    h.not_ge ((few_roots hs hp roots).trans bound)) hk

end Bariz.Turkey.TST2023.P8
