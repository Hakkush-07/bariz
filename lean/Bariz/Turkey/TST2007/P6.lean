module

public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Data.Set.Finite.Range
import Mathlib.Tactic.Linarith

/-!
# Turkey Team Selection Test 2007, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h143102p810848)

## Restatement

Write $1$ or $-1$ in each cell of a $2007\times2007$ board.
How many fillings have the property that the sum of the entries in
every square subboard has absolute value at most $1$?

## Solution

**Answer.** $2^{1006}-6$.

Every $2\times2$ square has sum zero. If some horizontal pair has
equal entries, the pair immediately above or below must consist of
two copies of the opposite sign. Thus these two columns alternate.
The $2\times2$ condition then forces all columns to alternate.
Otherwise all rows alternate.

Suppose the columns alternate. The first row determines the board.
Every even square has sum zero, while every odd square has the sum
of the corresponding interval of its first row. We must therefore
count sequences in which all odd intervals have sum $1$ or $-1$.

Write $s_i$ for the sum of the first $i$ terms, with $s_0=0$. Any
two prefix sums of opposite index parity differ by $1$ in absolute
value. If two even-indexed sums differ, every odd-indexed sum must
be their midpoint. Hence either all even-indexed sums coincide or
all odd-indexed sums coincide. Conversely either condition suffices,
since consecutive prefix sums differ by $1$ in absolute value.

In the first case the entries cancel in consecutive pairs starting
from the first term, with the last term free. In the second case
they cancel in pairs starting from the second term, with the first
term free. Each gives $2^{1004}$ sequences, and the two alternating
sequences are counted twice.

There are therefore $2^{1005}-2$ boards with alternating columns,
and as many with alternating rows. The two checkerboards were counted
twice, giving $2^{1006}-6$. $\square$

## Formalization

We treat boards of odd side $2m+1$, indexing from zero and extending
each row and board by zeros outside its domain.
-/

namespace Bariz.Turkey.TST2007.P6

open Finset

public abbrev Board := ℕ → ℕ → ℤ
private abbrev Row := ℕ → ℤ

@[expose] public def Sign (a : ℤ) : Prop := a = 1 ∨ a = -1

@[expose] public def Square (A : Board) (i j k : ℕ) :=
  ∑ a ∈ range k, ∑ b ∈ range k, A (i + a) (j + b)

public structure Valid (n : ℕ) (A : Board) : Prop where
  entries : ∀ i j, i < n → j < n → Sign (A i j)
  outside : ∀ i j, n ≤ i ∨ n ≤ j → A i j = 0
  bound : ∀ i j k, i + k ≤ n → j + k ≤ n → -1 ≤ Square A i j k ∧ Square A i j k ≤ 1

variable {m n i j k t : ℕ} {u : Row} {A : Board}

private def eps (i : ℕ) : ℤ := if i % 2 = 0 then 1 else -1

private lemma step (i : ℕ) : eps (i + 1) = -eps i := by
  unfold eps
  split_ifs <;> omega

private lemma unit (i : ℕ) : Sign (eps i) := by
  unfold eps Sign
  split <;> simp

private def Normal (n : ℕ) (u : Row) : Prop :=
  (∀ i, i < n → Sign (u i)) ∧ ∀ i, n ≤ i → u i = 0

private def pairs (n t : ℕ) : Set Row :=
  {u | Normal n u ∧ ∀ i, i + 1 < n → i % 2 = t → u (i + 1) = -u i}

private def rows (n : ℕ) := pairs n 0 ∪ pairs n 1

private def prefixSum (u : Row) (i : ℕ) := ∑ j ∈ range i, u j

private lemma next_sum (u : Row) (i : ℕ) :
    prefixSum u (i + 1) = prefixSum u i + u i := sum_range_succ _ _

private lemma fixed (h : u ∈ pairs n t) {a : ℕ} (ha : a ≤ n) (ht : a % 2 = t) :
    prefixSum u a = prefixSum u t := by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    by_cases lt : a < 2
    · rw [show a = t by omega]
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 2 := ⟨a - 2, by omega⟩
    have hb : b % 2 = t := by omega
    rw [next_sum, next_sum, h.2 b (by omega) hb, ih b (by omega) (by omega) hb]
    omega

private def Near (x y : ℤ) : Prop := x ≤ y + 1 ∧ y ≤ x + 1

private lemma difference (h : u ∈ pairs n t) (ht : t ≤ 1) (hi : 0 < i) (hi' : i ≤ n)
    (odd : i % 2 ≠ t) : Near (prefixSum u i) (prefixSum u t) := by
  obtain ⟨a, rfl⟩ : ∃ a, i = a + 1 := ⟨i - 1, by omega⟩
  have s := h.1.1 a (by omega)
  rw [next_sum, fixed h (show a ≤ n by omega) (by omega)]
  unfold Sign at s
  unfold Near
  omega

private lemma row_bound (h : u ∈ rows n) (hi : i ≤ n) (hj : j ≤ n) (odd : i % 2 ≠ j % 2) :
    Near (prefixSum u i) (prefixSum u j) := by
  have main {t} (ht : t ≤ 1) (hp : u ∈ pairs n t) : Near (prefixSum u i) (prefixSum u j) := by
    have side (a b : ℕ) (ha : a ≤ n) (hb : b ≤ n) (at' : a % 2 = t) (bt : b % 2 ≠ t) :
        Near (prefixSum u a) (prefixSum u b) := by
      rw [fixed hp ha at']
      by_cases zero : b = 0
      · have := hp.1.1 0 (by omega)
        rw [zero, show t = 1 by omega, next_sum]
        unfold Sign at this
        unfold Near
        omega
      exact (and_comm.mp (difference hp ht (by omega) hb bt))
    by_cases it : i % 2 = t
    · exact side i j hi hj it (by omega)
    exact and_comm.mp (side j i hj hi (by omega) it)
  exact h.elim (main (by decide : 0 ≤ 1)) (main (by decide : 1 ≤ 1))

private lemma from_bound (hn : Normal n u)
    (h : ∀ a b, a ≤ n → b ≤ n → a % 2 ≠ b % 2 → Near (prefixSum u a) (prefixSum u b)) :
    u ∈ rows n := by
  by_cases first : ∀ i, i + 1 < n → i % 2 = 0 → u (i + 1) = -u i
  · exact .inl ⟨hn, first⟩
  push Not at first
  obtain ⟨a, ha, e, bad⟩ := first
  have sep : prefixSum u a ≠ prefixSum u (a + 2) := by
    rw [next_sum, next_sum]
    omega
  have odd (b : ℕ) (hb : b ≤ n) (o : b % 2 = 1) :
      Near (prefixSum u a) (prefixSum u b) ∧ Near (prefixSum u (a + 2)) (prefixSum u b) :=
    ⟨h _ _ (by omega) hb (by omega), h _ _ (by omega) hb (by omega)⟩
  refine .inr ⟨hn, fun i hi o => ?_⟩
  have one := odd i (by omega) o
  have two := odd (i + 2) (by omega) (by omega)
  have sa := hn.1 a (by omega)
  have sb := hn.1 (a + 1) ha
  simp only [next_sum, Near, Sign] at one two sa sb sep
  omega

private def stripes (n : ℕ) (u : Row) (i j : ℕ) : ℤ := if i < n then eps i * u j else 0

private lemma first_row (hn : 0 < n) (u : Row) : stripes n u 0 = u := by
  funext j
  simp [stripes, hn, eps]

private lemma strip_sum (i k : ℕ) :
    (∑ l ∈ range k, eps (i + l)) = if k % 2 = 0 then 0 else eps i := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases h : k < 2
    · rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> simp
    obtain ⟨r, rfl⟩ : ∃ r, k = r + 2 := ⟨k - 2, by omega⟩
    rw [sum_range_succ, sum_range_succ, ih r (by omega), ← Nat.add_assoc, step]
    split_ifs <;> omega

private lemma stripe_square (hi : i + k ≤ n) (j : ℕ) (u : Row) :
    Square (stripes n u) i j k =
      (if k % 2 = 0 then 0 else eps i) * (prefixSum u (j + k) - prefixSum u j) := by
  unfold Square prefixSum
  rw [sum_range_add, add_sub_cancel_left, ← strip_sum, sum_mul]
  apply sum_congr rfl
  intro a ha
  rw [mul_sum]
  have := mem_range.mp ha
  simp only [stripes, ite_eq_left (show i + a < n by omega)]

private lemma stripes_iff (hn : 0 < n) : Valid n (stripes n u) ↔ u ∈ rows n := by
  constructor
  · intro h
    have normal : Normal n u := by
      constructor
      · intro j hj
        simpa only [first_row hn] using h.entries 0 j hn hj
      · intro j hj
        simpa only [first_row hn] using h.outside 0 j (.inr hj)
    have one (a b : ℕ) (ab : a ≤ b) (hb : b ≤ n) (odd : a % 2 ≠ b % 2) :
        Near (prefixSum u a) (prefixSum u b) := by
      have bound := h.bound 0 a (b - a) (by omega) (by omega)
      rw [stripe_square (by omega), ite_eq_right (by omega), show eps 0 = 1 by rfl,
        one_mul, Nat.add_sub_of_le ab] at bound
      unfold Near
      omega
    apply from_bound normal
    intro a b ha hb odd
    rcases le_total a b with le | le
    · exact one a b le hb odd
    · exact and_comm.mp (one b a le ha (Ne.symm odd))
  · intro row
    have normal : Normal n u := row.elim And.left And.left
    constructor
    · intro i j hi hj
      rw [stripes, ite_eq_left hi]
      rcases unit i with he | he <;> rcases normal.1 j hj with hv | hv <;> simp [Sign, he, hv]
    · intro i j h
      unfold stripes
      split
      · rw [normal.2 j (by omega), mul_zero]
      · rfl
    · intro i j k hi hj
      rw [stripe_square hi]
      split
      · simp
      · have ne := row_bound row (show j ≤ n by omega) hj (by omega)
        unfold Near at ne
        rcases unit i with h | h <;> rw [h] <;> omega

private def flip (A : Board) (i j : ℕ) := A j i

private lemma Valid.transpose (h : Valid n A) : Valid n (flip A) := by
  refine ⟨fun i j hi hj => h.entries j i hj hi,
    fun i j he => h.outside j i he.symm, fun i j k hi hj => ?_⟩
  have eq : Square (flip A) i j k = Square A j i k := by
    unfold Square flip
    rw [sum_comm]
  rw [eq]
  exact h.bound j i k hj hi

private def Vertical (n : ℕ) (A : Board) :=
  ∀ i j, i + 1 < n → j < n → A (i + 1) j = -A i j

private lemma propagate (f : ℕ → ℤ) (h : ∀ i, i + 1 < n → f (i + 1) = -f i)
    (hi : i < n) : f i = eps i * f 0 := by
  induction i with
  | zero => simp [eps]
  | succ i ih => rw [h i hi, ih (by omega), step, neg_mul]

private lemma alternating (h : Valid n A) : Vertical n A ∨ Vertical n (flip A) := by
  have block (i j : ℕ) (hi : i + 1 < n) (hj : j + 1 < n) :
      A i j + A i (j + 1) + A (i + 1) j + A (i + 1) (j + 1) = 0 := by
    have b := h.bound i j 2 hi hj
    have a := h.entries i j (by omega) (by omega)
    have c := h.entries (i + 1) j hi (by omega)
    have d := h.entries i (j + 1) (by omega) hj
    have e := h.entries (i + 1) (j + 1) hi hj
    simp only [Square, sum_range_succ, range_zero, sum_empty, zero_add, add_zero, Sign] at *
    omega
  by_cases hor : Vertical n (flip A)
  · exact .inr hor
  unfold Vertical flip at hor
  push Not at hor
  obtain ⟨j, i, hj, hi, bad⟩ := hor
  let f := fun x => A x j + A x (j + 1)
  have recF (x) (hx : x + 1 < n) : f (x + 1) = -f x := by
    unfold f
    have := block x j hx hj
    omega
  have nonzero (x) (hx : x < n) : f x ≠ 0 := by
    rw [propagate f recF hx]
    have ne : f i ≠ 0 := by unfold f; omega
    rw [propagate f recF hi] at ne
    exact mul_ne_zero (by rcases unit x with a | a <;> simp [a]) (right_ne_zero_of_mul ne)
  left
  intro x y hx hy
  let g := fun b => A x b + A (x + 1) b
  have recG (b) (hb : b + 1 < n) : g (b + 1) = -g b := by
    unfold g
    have := block x b hx hb
    omega
  have gj : g j = 0 := by
    have ne := nonzero x (by omega)
    have a := h.entries x j (by omega) (by omega)
    have b := h.entries x (j + 1) (by omega) hj
    have c := h.entries (x + 1) j hx (by omega)
    have d := h.entries (x + 1) (j + 1) hx hj
    have z := block x j hx hj
    unfold Sign at a b c d
    unfold f at ne
    unfold g
    omega
  rw [propagate g recG (by omega)] at gj
  have g0 := (mul_eq_zero.mp gj).resolve_left (by rcases unit j with a | a <;> simp [a])
  have gy := propagate g recG hy
  rw [g0, mul_zero] at gy
  unfold g at gy
  omega

private lemma restore (h : Valid n A) (v : Vertical n A) :
    stripes n (A 0) = A := by
  funext i j
  unfold stripes
  split
  · by_cases hj : j < n
    · exact (propagate (fun i => A i j) (fun i hi => v i j hi hj) (by assumption)).symm
    rw [h.outside 0 j (.inr (by omega)), mul_zero, h.outside i j (.inr (by omega))]
  · exact (h.outside i j (.inl (by omega))).symm

private lemma boards (hn : 0 < n) :
    {A | Valid n A} = stripes n '' rows n ∪ flip '' (stripes n '' rows n) := by
  ext A
  constructor
  · intro h
    rcases alternating h with v | v
    · have eq := restore h v
      exact .inl ⟨A 0, (stripes_iff hn).mp (by rw [eq]; exact h), eq⟩
    · have eq := restore h.transpose v
      exact .inr ⟨flip A, ⟨flip A 0, (stripes_iff hn).mp (by rw [eq]; exact h.transpose), eq⟩, rfl⟩
  · rintro (⟨u, hu, rfl⟩ | ⟨_, ⟨u, hu, rfl⟩, rfl⟩)
    · exact (stripes_iff hn).mpr hu
    · exact ((stripes_iff hn).mpr hu).transpose

private def signBit (b : Bool) : ℤ := if b then 1 else -1

private lemma signBit_inj : Function.Injective signBit := by
  intro a b
  cases a <;> cases b <;> simp [signBit]

private lemma toBit {x : ℤ} (s : Sign x) : signBit (decide (x = 1)) = x := by
  rcases s with rfl | rfl <;> simp [signBit]

/-- For either pairing, position 2j supplies the free sign of block j. -/
private def patterns (m t : ℕ) (f : Fin (m + 1) → Bool) (i : ℕ) : ℤ :=
  if h : i < 2 * m + 1 ∧ t ≤ 1 then
    eps i * signBit (f ⟨(i + t) / 2, by omega⟩)
  else 0

private lemma pattern_even (ht : t ≤ 1) (f : Fin (m + 1) → Bool) (j : Fin (m + 1)) :
    patterns m t f (2 * j.val) = signBit (f j) := by
  unfold patterns
  rw [dite_eq_left (by omega)]
  have slot : (⟨(2 * j.val + t) / 2, by omega⟩ : Fin (m + 1)) = j := Fin.ext (by dsimp; omega)
  rw [slot, show eps (2 * j.val) = 1 by unfold eps; rw [ite_eq_left (by omega)], one_mul]

private lemma paired (ht : t ≤ 1) : pairs (2 * m + 1) t = Set.range (patterns m t) := by
  ext u
  constructor
  · intro h
    let f := fun j : Fin (m + 1) => decide (u (2 * j.val) = 1)
    have even (j : Fin (m + 1)) : signBit (f j) = u (2 * j.val) :=
      toBit (h.1.1 _ (by omega))
    refine ⟨f, ?_⟩
    funext i
    by_cases hi : i < 2 * m + 1
    · let j : Fin (m + 1) := ⟨(i + t) / 2, by omega⟩
      have eq : j.val = (i + t) / 2 := rfl
      unfold patterns
      rw [dite_eq_left ⟨hi, ht⟩]
      change eps i * signBit (f j) = u i
      rw [even]
      unfold eps
      split
      · rw [show 2 * j.val = i by omega, one_mul]
      rw [neg_one_mul]
      by_cases zero : t = 0
      · have aux := h.2 (2 * j.val) (by omega) (by omega)
        rwa [show 2 * j.val + 1 = i by omega, eq_comm] at aux
      · rw [show 2 * j.val = i + 1 by omega, h.2 i (by omega) (by omega), neg_neg]
    · rw [patterns, dite_eq_right (by omega), h.1.2 i (by omega)]
  · rintro ⟨f, rfl⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i hi
      rw [patterns, dite_eq_left ⟨hi, ht⟩]
      unfold signBit
      rcases unit i with h | h <;> rw [h] <;> split <;> simp [Sign]
    · intro i hi
      rw [patterns, dite_eq_right (by omega)]
    · intro i hi h
      rw [patterns, patterns, dite_eq_left ⟨hi, ht⟩, dite_eq_left (by omega), step, neg_mul]
      congr 4
      apply Fin.ext
      dsimp
      omega

private lemma count_pairs (m : ℕ) (ht : t ≤ 1) :
    (pairs (2 * m + 1) t).ncard = 2 ^ (m + 1) := by
  have inj : Function.Injective (patterns m t) := by
    intro f g e
    funext i
    apply signBit_inj
    rw [← pattern_even ht f i, ← pattern_even ht g i, e]
  rw [paired ht, Set.ncard_range_of_injective inj]
  simp [Nat.card_eq_fintype_card]

private def checkers (n : ℕ) := pairs n 0 ∩ pairs n 1

private lemma checkers_iff : u ∈ checkers n ↔
    Normal n u ∧ ∀ i, i + 1 < n → u (i + 1) = -u i := by
  constructor
  · intro h
    refine ⟨h.1.1, fun i hi => ?_⟩
    by_cases e : i % 2 = 0
    · exact h.1.2 _ hi e
    exact h.2.2 i hi (by omega)
  · exact fun h => ⟨⟨h.1, fun i hi _ => h.2 i hi⟩, ⟨h.1, fun i hi _ => h.2 i hi⟩⟩

private lemma count_checkers (hn : 0 < n) : (checkers n).ncard = 2 := by
  let g := fun b i => if i < n then eps i * signBit b else 0
  have eq : checkers n = Set.range g := by
    ext u
    rw [checkers_iff]
    constructor
    · rintro ⟨h, alt⟩
      refine ⟨decide (u 0 = 1), ?_⟩
      funext i
      simp only [g, toBit (h.1 0 hn)]
      split
      · exact (propagate u alt (by assumption)).symm
      · exact (h.2 i (by omega)).symm
    · rintro ⟨b, rfl⟩
      refine ⟨⟨fun i hi => ?_, fun i hi => ?_⟩, fun i hi => ?_⟩
      · simp only [g, ite_eq_left hi]
        rcases unit i with e | e <;> cases b <;> simp [Sign, e, signBit]
      · simp [g, Nat.not_lt.mpr hi]
      · simp only [g, ite_eq_left hi, ite_eq_left (show i < n by omega), step, neg_mul]
  have inj : Function.Injective g := by
    intro a b h
    have eq0 := congrFun h 0
    exact signBit_inj (by simpa [g, eps, hn] using eq0)
  rw [eq, Set.ncard_range_of_injective inj]
  simp [Nat.card_eq_fintype_card]

private lemma overlap (hn : 0 < n) :
    stripes n '' rows n ∩ flip '' (stripes n '' rows n) = stripes n '' checkers n := by
  ext A
  constructor
  · rintro ⟨⟨u, hu, rfl⟩, _, ⟨v, _, rfl⟩, eq⟩
    refine ⟨u, checkers_iff.mpr ⟨hu.elim And.left And.left, fun i hi => ?_⟩, rfl⟩
    have row := congrFun eq 0
    rw [first_row hn] at row
    rw [← row]
    simp only [flip, stripes, ite_eq_left hi, ite_eq_left (show i < n by omega), step, neg_mul]
  · rintro ⟨u, hu, rfl⟩
    have mem : stripes n u ∈ stripes n '' rows n := ⟨u, .inl hu.1, rfl⟩
    obtain ⟨h, alt⟩ := checkers_iff.mp hu
    refine ⟨mem, _, mem, ?_⟩
    funext i j
    unfold flip stripes
    split_ifs with hj hi hi
    · rw [propagate u alt hi, propagate u alt hj]
      ring
    · rw [h.2 _ (by omega), mul_zero]
    · rw [h.2 _ (by omega), mul_zero]
    · rfl

public theorem count (m : ℕ) :
    {A | Valid (2 * m + 1) A}.ncard + 6 = 2 ^ (m + 3) := by
  let n := 2 * m + 1
  have hn : 0 < n := Nat.zero_lt_succ _
  have fin (t) (ht : t ≤ 1) : (pairs n t).Finite := by
    unfold n
    rw [paired ht]
    exact Set.finite_range _
  have fr : (rows n).Finite := (fin 0 (by decide)).union (fin 1 le_rfl)
  have cr := Set.ncard_union_add_ncard_inter _ _ (fin 0 (by decide)) (fin 1 le_rfl)
  change (rows n).ncard + (checkers n).ncard = _ at cr
  rw [count_checkers hn, count_pairs m (by decide : 0 ≤ 1), count_pairs m le_rfl] at cr
  have fs := fr.image (stripes n)
  have cb := Set.ncard_union_add_ncard_inter _ _ fs (fs.image flip)
  have inject : Function.Injective flip := fun _ _ h => congrArg flip h
  have si : Function.Injective (stripes n) := by
    intro u v h
    rw [← first_row hn u, ← first_row hn v, h]
  rw [← boards hn, overlap hn, Set.ncard_image_of_injective _ inject,
    Set.ncard_image_of_injective _ si, Set.ncard_image_of_injective _ si, count_checkers hn] at cb
  change {A | Valid n A}.ncard + 6 = _
  rw [pow_succ, pow_succ]
  omega

public theorem solution : {A | Valid 2007 A}.ncard = 2 ^ 1006 - 6 := by
  have h := count 1003
  rw [show 2 * 1003 + 1 = 2007 by decide, show 1003 + 3 = 1006 by decide] at h
  exact Nat.eq_sub_of_add_eq h

end Bariz.Turkey.TST2007.P6
