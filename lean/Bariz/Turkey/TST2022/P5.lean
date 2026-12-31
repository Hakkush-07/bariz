module

public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Bounds.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat

/-!
# Turkey Team Selection Test 2022, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2800675p24671050)

## Restatement

There are $2022$ equally spaced points on a circle. We choose $k$ arcs
with endpoints among these points. Their lengths are pairwise distinct
and no arc contains another. Find the largest possible $k$.

## Solution

**Answer.** $1011$. In general, for $n\ge2$ equally spaced points the
answer is $\lceil n/2\rceil$.

Number the points clockwise from $0$ to $n-1$, starting at the beginning
of a longest chosen arc. Measure lengths in steps. For an arc starting at
$s$ with length $l$, record its endpoint as $s+l$, even if this exceeds
$n-1$. Starts are distinct, and endpoints strictly increase with starts,
since otherwise one arc would contain another.

Let the longest and shortest lengths be $L,m$, with the shortest arc
starting at $j$. The arcs starting at or before $j$ have endpoints
between $L$ and $j+m$, so there are at most $j+m-L+1$ of them. At most
$n-1-j$ arcs start later. Consequently
$$
k\le n-(L-m)\le n-k+1,
$$
where the last step uses the distinctness of the lengths.

Conversely, for $0\le i<\lceil n/2\rceil$ take the arc starting at $i$
with length $i+1$. Its endpoint is $2i+1$, so the endpoints increase
strictly and the last is at most $n$. Thus no arc contains another.
$\square$
-/

namespace Bariz.Turkey.TST2022.P5

open Finset

/-- An oriented arc, measured clockwise in steps between consecutive points. -/
public structure Arc where
  start : ℕ
  len : ℕ
deriving DecidableEq

/-- Lift the arc to [start, start + len] on the number line.
An arc it contains can start in the current or the following lap. -/
@[expose] public def Contains (n : ℕ) (a b : Arc) : Prop :=
  (a.start ≤ b.start ∧ b.start + b.len ≤ a.start + a.len) ∨
  b.start + n + b.len ≤ a.start + a.len

@[expose] public def Valid (n : ℕ) (S : Finset Arc) : Prop :=
  (∀ a ∈ S, a.start < n ∧ 0 < a.len ∧ a.len < n) ∧
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → a.len ≠ b.len ∧ ¬Contains n a b

variable {n : ℕ} {S : Finset Arc}

private def offset (n origin : ℕ) (a : Arc) : ℕ :=
  if origin ≤ a.start then a.start - origin else a.start + n - origin

/-- Noncontainment makes the lifted ends strictly increasing from any origin. -/
private lemma ordered (h : Valid n S) {o : ℕ} (ho : o < n)
    {a b : Arc} (ha : a ∈ S) (hb : b ∈ S) (ne : a ≠ b)
    (le : offset n o a ≤ offset n o b) :
    offset n o a < offset n o b ∧ offset n o a + a.len < offset n o b + b.len := by
  have ea := (h.1 _ ha).1
  have eb := (h.1 _ hb).1
  have ab := (h.2 _ ha _ hb ne).2
  have ba := (h.2 _ hb _ ha ne.symm).2
  unfold Contains at ab ba
  unfold offset at le ⊢
  split_ifs at * <;> omega

private lemma upper (h : Valid n S) : S.card ≤ (n + 1) / 2 := by
  rcases S.eq_empty_or_nonempty with rfl | nonempty
  · simp
  obtain ⟨A, ha, longest⟩ := S.exists_max_image Arc.len nonempty
  obtain ⟨B, hb, shortest⟩ := S.exists_min_image Arc.len nonempty
  have span : S.card ≤ A.len + 1 - B.len := by
    rw [← Nat.card_Ico]
    apply card_le_card_of_injOn Arc.len
    · exact fun a x => mem_Ico.mpr ⟨shortest a x, Nat.lt_succ_of_le (longest a x)⟩
    · exact fun a x b y e => by_contra fun ne => (h.2 a x b y ne).1 e
  let s := offset n A.start
  have origin := (h.1 A ha).1
  have start : s A = 0 := by simp [s, offset]
  have bound (a : Arc) (x : a ∈ S) : s a < n := by
    have := (h.1 _ x).1
    unfold s offset
    split <;> omega
  have after (a : Arc) (x : a ∈ S) : A.len ≤ s a + a.len := by
    by_cases eq : A = a
    · rw [← eq, start, zero_add]
    · have e : s A + A.len < s a + a.len :=
        (ordered h origin ha x eq (by change s A ≤ s a; omega)).2
      omega
  have before (a : Arc) (x : a ∈ S) (le : s a ≤ s B) :
      s a + a.len ≤ s B + B.len := by
    by_cases e : a = B
    · rw [e]
    · exact (ordered h origin x hb e le).2.le
  -- Count endpoints through B, then starts shifted by the shortest length.
  let code (a : Arc) := if s a ≤ s B then s a + a.len else s a + B.len
  have strict {a b : Arc} (x : a ∈ S) (y : b ∈ S) (ne : a ≠ b) (le : s a ≤ s b) :
      code a < code b := by
    have ord : s a < s b ∧ s a + a.len < s b + b.len := ordered h origin x y ne le
    unfold code
    split
    · next e =>
        have := before a x e
        split <;> omega
    · split <;> omega
  have count : S.card ≤ n + B.len - A.len := by
    rw [← Nat.card_Ico]
    apply card_le_card_of_injOn code
    · intro a x
      have low := after B hb
      have right := bound B hb
      apply mem_Ico.mpr
      unfold code
      split
      · next e => exact ⟨after a x, (before a x e).trans_lt (by omega)⟩
      · have := bound a x
        omega
    · intro a x b y e
      by_contra ne
      rcases le_total (s a) (s b) with le | le
      · exact (strict x y ne le).ne e
      · exact (strict y x (Ne.symm ne) le).ne' e
  have := longest B hb
  have := (h.1 A ha).2.2
  omega

private def fromIndex (i : ℕ) : Arc := ⟨i, i + 1⟩

public theorem maximum (n : ℕ) (hn : 2 ≤ n) :
    IsGreatest {k | ∃ S : Finset Arc, Valid n S ∧ S.card = k} ((n + 1) / 2) := by
  constructor
  · refine ⟨(range ((n + 1) / 2)).image fromIndex, ⟨?_, ?_⟩, ?_⟩
    · intro a ha
      obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
      replace hi := mem_range.mp hi
      dsimp [fromIndex]
      omega
    · intro a ha b hb ne
      obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hb
      have diff : i ≠ j := fun e => ne (congrArg _ e)
      replace hi := mem_range.mp hi
      replace hj := mem_range.mp hj
      dsimp [fromIndex, Contains]
      omega
    · rw [card_image_of_injective _ (show Function.Injective fromIndex from
        fun _ _ e => congrArg Arc.start e), card_range]
  · rintro _ ⟨_, valid, rfl⟩
    exact upper valid

public theorem solution :
    IsGreatest {k | ∃ S : Finset Arc, Valid 2022 S ∧ S.card = k} 1011 :=
  maximum 2022 (by decide)

end Bariz.Turkey.TST2022.P5
