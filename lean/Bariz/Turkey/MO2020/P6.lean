module

public import Mathlib.Data.ZMod.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Bounds.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Choose

/-!
# Turkey Mathematical Olympiad 2020, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2479410p20802085)

## Restatement

Mark $2021$ points on a circle and colour each with one of $k$ colours.
For every marked point $P$ and every colour $r$, there is an arc containing $P$
on which at least half the marked points have colour $r$. Find the largest
possible value of $k$.

## Solution

**Answer.** $2$.

Fix a colour, say red. Give each red point weight $1$ and every other
point weight $-1$. Take any nonred point $P$ and an arc through it with
nonnegative total weight. Cut the arc at $P$, including $P$ on both
sides. At least one side has nonnegative weight, since the two weights
add up to at least $-1$.

So we can start at $P$ and go in one direction until the sum first
reaches $0$. We must end at a red point $Q$. Record $Q$ and the direction.
No two starting points can give the same record. Otherwise one of the
two arcs is longer, and removing the shorter leaves a nonempty initial
part of the longer with sum $0$, a contradiction.

Thus the number of nonred points is at most twice the number of red
points. Each colour occurs at least $\lceil2021/3\rceil=674$ times, so
there are at most two colours.

Conversely, colour the points alternately around the circle, with the
first and last getting the same colour. Every point has a neighbour of
the other colour, so a two-point arc suffices.

In fact, for $n\ge2$ points, three colours are possible precisely when
$3\mid n$. Indeed, each must occur at least $n/3$ times, so all three
counts must be $n/3$. Conversely, repeat the three colours in order so
that every point sees the other two colours at its two neighbours.
$\square$
-/

namespace Bariz.Turkey.MO2020.P6

open Finset
open scoped Fin.CommRing

variable {n k : ℕ} [NeZero n]

/-- From x move j steps clockwise or counterclockwise. -/
@[expose] public def move (x : Fin n) (b : Bool) (j : ℕ) : Fin n :=
  x + (if b then 1 else -1) * (j : Fin n)

@[expose] public def weight (c : Fin n → Fin k) (r : Fin k) (x : Fin n) : ℤ :=
  if c x = r then 1 else -1

@[expose] public def score (c : Fin n → Fin k) (r : Fin k) (x : Fin n) (b : Bool) (m : ℕ) :=
  ∑ j ∈ range m, weight c r (move x b j)

/-- An arc through x extends l steps one way and t the other.
Both sums include x, so its weight is subtracted once. -/
@[expose] public def Valid (c : Fin n → Fin k) : Prop :=
  ∀ x r, ∃ l t : ℕ, l + t + 1 ≤ n ∧
    weight c r x ≤ score c r x true (l+1) + score c r x false (t+1)

variable {c : Fin n → Fin k} {r : Fin k} {x y : Fin n} {b : Bool} {j l : ℕ}

private lemma next (x : Fin n) (b : Bool) (i j : ℕ) :
    move x b (i+j) = move (move x b i) b j := by
  simp [move, mul_add, add_assoc]

private lemma split_score (c : Fin n → Fin k) (r : Fin k) (x : Fin n) (b : Bool) (i j : ℕ) :
    score c r x b (i+j) = score c r x b i + score c r (move x b i) b j := by
  simp [score, sum_range_add, next]

private lemma one (c : Fin n → Fin k) (r : Fin k) (x : Fin n) (b : Bool) :
    score c r x b 1 = weight c r x := by simp [score, move]

private structure First (c : Fin n → Fin k) (r : Fin k) (x : Fin n) (b : Bool) (j : ℕ) : Prop where
  balanced : score c r x b (j+1) = 0
  endpoint : c (move x b j) = r
  shorter : ∀ i, 0 < i → i ≤ j → score c r x b i < 0

/-- Some direction from x has a first return to balance. -/
private lemma first (h : Valid c) (hx : c x ≠ r) : ∃ b j, First c r x b j := by
  obtain ⟨l, t, _, good⟩ := h x r
  have neg : weight c r x = -1 := by simp [weight, hx]
  have dir : ∃ b, ∃ j, 0 ≤ score c r x b (j+1) := by
    by_cases h₁ : 0 ≤ score c r x true (l+1)
    · exact ⟨true, l, h₁⟩
    · exact ⟨false, t, by omega⟩
  obtain ⟨b, hb⟩ := dir
  let j := Nat.find hb
  have endScore : 0 ≤ score c r x b (j+1) := Nat.find_spec hb
  have short (i : ℕ) (hi : 0 < i) (le : i ≤ j) : score c r x b i < 0 := by
    cases i with
    | zero => omega
    | succ i => exact lt_of_not_ge (Nat.find_min hb (show i < j by omega))
  have pos : 0 < j := by
    by_contra! hz
    rw [show j = 0 by omega, one] at endScore
    omega
  have prev := short j pos le_rfl
  have eq := split_score c r x b j 1
  rw [one, weight] at eq
  split at eq
  · next hj => exact ⟨b, j, by omega, hj, short⟩
  · omega

/-- If two balanced arcs have the same last point and direction,
the shorter would leave a balanced initial part of the longer. -/
private lemma no_longer (hx : First c r x b j) (hy : First c r y b l)
    (same : move x b j = move y b l) : j ≤ l := by
  by_contra! lt
  have eq : move x b (j-l) = y := by
    have h := next x b (j-l) l
    rw [Nat.sub_add_cancel lt.le, same] at h
    exact add_right_cancel h.symm
  have total := split_score c r x b (j-l) (l+1)
  rw [show j-l+(l+1) = j+1 by omega, eq, hx.balanced, hy.balanced] at total
  have := hx.shorter (j-l) (by omega) (by omega)
  omega

private lemma third (h : Valid c) (r : Fin k) :
    n ≤ 3 * (univ.filter fun x => c x = r).card := by
  let S := univ.filter fun x => c x = r
  have get (x : Fin n) (hx : x ∈ Sᶜ) : ∃ b j, First c r x b j :=
    first h (by simpa [S] using hx)
  choose! dir len hl using get
  let code (x : Fin n) := (move x (dir x) (len x), dir x)
  have bound : Sᶜ.card ≤ (S ×ˢ (univ : Finset Bool)).card := by
    apply card_le_card_of_injOn code
    · intro x hx
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, (hl x hx).endpoint⟩, mem_univ _⟩
    · intro x hx y hy eq
      obtain ⟨endEq, d⟩ := Prod.mk.inj eq
      have fy := hl y hy
      rw [← d] at endEq fy
      have j := le_antisymm (no_longer (hl x hx) fy endEq) (no_longer fy (hl x hx) endEq.symm)
      rw [j] at endEq
      exact add_right_cancel endEq
  rw [card_compl, Fintype.card_fin, card_product, card_univ, Fintype.card_bool] at bound
  change n ≤ 3 * S.card
  omega

private lemma upper (h : Valid c) : k * ((n + 2) / 3) ≤ n := by
  have count : n = ∑ r : Fin k, (univ.filter fun x => c x = r).card := by
    simpa using (card_eq_sum_card_fiberwise (s := univ) (t := univ)
      (f := c) (fun x _ => mem_univ _))
  have bound (r : Fin k) : (n + 2) / 3 ≤ (univ.filter fun x => c x = r).card := by
    have := third h r
    omega
  have big := sum_le_sum (s := univ) (fun r _ => bound r)
  rw [sum_const, card_univ, Fintype.card_fin, ← count] at big
  exact big

private lemma neighbours (hn : 2 ≤ n)
    (seen : ∀ (x : Fin n) r, c x = r ∨ c (x + 1) = r ∨ c (x - 1) = r) : Valid c := by
  intro x r
  rcases seen x r with here | right | left
  · exact ⟨0, 0, by omega, by simp [one, weight, here]⟩
  · refine ⟨1, 0, hn, ?_⟩
    rw [split_score, one, one, one]
    simp only [move, ↓reduceIte, Nat.cast_one, mul_one]
    simp [weight, right]
    split <;> omega
  · refine ⟨0, 1, hn, ?_⟩
    rw [one, split_score, one, one]
    simp only [move, Bool.false_eq_true, ↓reduceIte, Nat.cast_one, mul_one, ← sub_eq_add_neg]
    simp [weight, left]
    split <;> omega

private lemma succ_val (hn : 2 ≤ n) (x : Fin n) :
    (x + 1).val = if x.val + 1 = n then 0 else x.val + 1 := by
  have h1 : (1 : Fin n).val = 1 := by
    rw [← Nat.cast_one (R := Fin n), Fin.val_natCast, Nat.mod_eq_of_lt hn]
  rw [Fin.val_add, h1]
  split
  · next e => rw [e, Nat.mod_self]
  · rw [Nat.mod_eq_of_lt (by omega)]

private lemma alternating (hn : 2 ≤ n) : ∃ c : Fin n → Fin 2, Valid c := by
  refine ⟨fun x => ⟨x.val % 2, by omega⟩, neighbours hn ?_⟩
  intro x r
  simp only [Fin.ext_iff]
  have f := succ_val hn x
  have g := succ_val hn (x - 1)
  rw [sub_add_cancel] at g
  split_ifs at f g <;> omega

private lemma three_colours (hn : 2 ≤ n) (hn' : n % 3 = 0) :
    ∃ c : Fin n → Fin 3, Valid c := by
  refine ⟨fun x => ⟨x.val % 3, by omega⟩, neighbours hn ?_⟩
  intro x r
  simp only [Fin.ext_iff]
  have f := succ_val hn x
  have g := succ_val hn (x - 1)
  rw [sub_add_cancel] at g
  split_ifs at f g <;> omega

public theorem maximum (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    IsGreatest {k | ∃ c : Fin n → Fin k, Valid c} (if n % 3 = 0 then 3 else 2) := by
  constructor
  · split
    · next h => exact three_colours hn h
    · exact alternating hn
  · rintro k ⟨c, h⟩
    have bound := upper h
    split
    · by_contra! bad
      have := (Nat.mul_le_mul_right ((n+2)/3) (show 4 ≤ k by omega)).trans bound
      omega
    · by_contra! bad
      have := (Nat.mul_le_mul_right ((n+2)/3) (show 3 ≤ k by omega)).trans bound
      omega

public theorem solution : IsGreatest {k | ∃ c : Fin 2021 → Fin k, Valid c} 2 :=
  maximum 2021 (by decide)

end Bariz.Turkey.MO2020.P6
