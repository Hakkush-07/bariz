module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Logic.Function.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fin.VecNotation

/-!
# Turkey JBMO Team Selection Test 2025, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3566386p34801615)

## Restatement

Let $n$ be a positive integer. Aslı and Zehra play on an $n\times n$ board
that initially holds $10n^2$ stones. In each move, Aslı chooses a row or
column containing two squares with different numbers of stones. Zehra
redistributes the stones in that line so that the numbers in any two of
its squares differ by at most one. The number of stones must change in
at least one square.

For which $n$ can Aslı guarantee that all squares have the same number of
stones after finitely many moves, regardless of the initial distribution?

## Solution

**Answer.** $n=1,2$.

For any positive integer $m$, with $mn^2$ stones Aslı can guarantee a win
exactly when $n=1$ or $n=2$. Here $m=10$.
A single square is already equalized.

**Case 1.** On a $2\times 2$ board, Aslı first balances both rows, skipping any row
whose entries already differ by at most one. The column sums differ by at
most two and add to $4m$, so they are either both $2m$ or $2m-1$ and $2m+1$.

In the second case both rows have one extra stone on the same side. Aslı
chooses the first row. Its entries differ by one, so the only balanced
redistributions are the original pair and its reversal. Since Zehra must
change a square, she has to swap the entries. Both columns now sum to $2m$.
Balancing each column gives $m$ stones per square in at most five moves overall.

**Case 2.** For $n\ge 3$, put $m-1$ and $m+1$ in two squares in different rows and
columns and $m$ everywhere else. Any eligible row contains exactly one exceptional
square. Zehra swaps it with an entry of $m$ in a column containing neither
exception. Such a column exists, and the new row is balanced. The exceptions
still lie in different rows and columns. The same response works for a column
move, so Zehra can keep the board unequal indefinitely. $\square$
-/

namespace Bariz.Turkey.JTST2025.P2

open Function

public abbrev Line (n : ℕ) := Fin n → ℕ
public abbrev Board (n : ℕ) := Fin n → Line n

variable {m n k : ℕ} {b : Board n}

@[expose] public def total (b : Board n) : ℕ := ∑ i, ∑ j, b i j

@[expose] public def transpose (b : Board n) : Board n := fun i j => b j i

@[expose] public def Eligible (x : Line n) : Prop := ∃ i j, x i ≠ x j

/-- Both orders of the indices are included in this inequality. -/
@[expose] public def Balanced (x : Line n) : Prop := ∀ i j, x i ≤ x j + 1

/-- Zehra redistributes the stones on the chosen line and must change it. -/
public structure Reply (x y : Line n) : Prop where
  sum : ∑ i, y i = ∑ i, x i
  balanced : Balanced y
  changed : y ≠ x

/-- Aslı can force equality in at most the given number of moves. She picks
a nonconstant line with a legal reply, then must win against every such reply.
A column move is a row move on the transposed board. -/
public inductive WinsIn : ℕ → Board n → Prop where
  | done {k : ℕ} {b : Board n} (equal : ∃ t, ∀ i j, b i j = t) : WinsIn k b
  | row {k : ℕ} {b : Board n} (i : Fin n) (choose : Eligible (b i)) (legal : ∃ y, Reply (b i) y)
      (next : ∀ y, Reply (b i) y → WinsIn k (update b i y)) : WinsIn (k + 1) b
  | col {k : ℕ} {b : Board n} (j : Fin n) (choose : Eligible (transpose b j))
      (legal : ∃ y, Reply (transpose b j) y)
      (next : ∀ y, Reply (transpose b j) y → WinsIn k (transpose (update (transpose b) j y))) :
      WinsIn (k + 1) b

/-- Aslı must be able to win from every board with average $m$. -/
@[expose] public def AsliWinsWith (m n : ℕ) : Prop :=
  ∀ b : Board n, total b = m * n ^ 2 → ∃ k, WinsIn k b

@[expose] public def AsliWins (n : ℕ) : Prop := AsliWinsWith 10 n

lemma WinsIn.extra (h : WinsIn k b) : WinsIn (k + 1) b := by
  induction h with
  | done eq => exact .done eq
  | row i choose legal _ ih => exact .row i choose legal ih
  | col i choose legal _ ih => exact .col i choose legal ih

lemma WinsIn.transposed (h : WinsIn k b) : WinsIn k (transpose b) := by
  induction h with
  | done eq =>
    obtain ⟨t, ht⟩ := eq
    exact .done ⟨t, fun i j => ht j i⟩
  | row i choose legal _ ih => exact .col i choose legal ih
  | col i choose legal _ ih => exact .row i choose legal ih

/-! ### Aslı's strategy on a two-by-two board -/

lemma balanced_pair {x : Line 2} :
    Balanced x ↔ x 0 ≤ x 1 + 1 ∧ x 1 ≤ x 0 + 1 := by
  simp [Balanced, Fin.forall_fin_two]

lemma Reply.sum_pair {x y : Line 2} (h : Reply x y) : y 0 + y 1 = x 0 + x 1 := by
  simpa only [Fin.sum_univ_two] using h.sum

/-- A line which is already balanced can be skipped. Otherwise, rounding
half its sum down and up exhibits one legal redistribution. -/
lemma balance_row {b : Board 2} (i : Fin 2)
    (next : ∀ y, Balanced y → y 0 + y 1 = b i 0 + b i 1 → WinsIn k (update b i y)) :
    WinsIn (k + 1) b := by
  by_cases h : Balanced (b i)
  · simpa only [update_eq_self] using (next (b i) h rfl).extra
  have diff : b i 0 ≠ b i 1 := by rw [balanced_pair] at h; omega
  refine .row i ⟨0, 1, diff⟩ ?_ fun y hy => next y hy.balanced hy.sum_pair
  let s := b i 0 + b i 1
  let y : Line 2 := ![s / 2, (s + 1) / 2]
  have bal : Balanced y := by
    simp [balanced_pair, y]
    omega
  refine ⟨y, ?_, bal, fun eq => h (eq ▸ bal)⟩
  simp [Fin.sum_univ_two, y, s]
  omega

/-- In at most two moves both rows can be balanced with their original sums. -/
lemma balance_rows {b : Board 2}
    (next : ∀ c : Board 2, Balanced (c 0) → Balanced (c 1) →
      c 0 0 + c 0 1 = b 0 0 + b 0 1 → c 1 0 + c 1 1 = b 1 0 + b 1 1 → WinsIn k c) :
    WinsIn (k + 2) b := by
  apply balance_row 0
  intro x hx sx
  apply balance_row 1
  intro y hy sy
  apply next <;> simp_all

/-- If both columns sum to $2m$, balancing them forces every entry to be $m$. -/
lemma finish_columns {b : Board 2} (left : b 0 0 + b 1 0 = 2 * m)
    (right : b 0 1 + b 1 1 = 2 * m) : WinsIn 2 b := by
  suffices WinsIn (0 + 2) (transpose b) from this.transposed
  apply balance_rows
  intro c h₀ h₁ s₀ s₁
  refine .done ⟨m, ?_⟩
  simp only [balanced_pair, transpose, Fin.forall_fin_two] at *
  omega

/-- In a balanced but unequal pair, Zehra has to swap the entries. -/
lemma forced_swap {x : Line 2} (bal : Balanced x) (diff : x 0 ≠ x 1) :
    (∃ y, Reply x y) ∧ ∀ y, Reply x y → y 0 = x 1 ∧ y 1 = x 0 := by
  rw [balanced_pair] at bal
  constructor
  · refine ⟨![x 1, x 0], ?_, ?_, ?_⟩
    · simp [Fin.sum_univ_two, add_comm]
    · simp [balanced_pair, bal.1, bal.2]
    · exact fun h => diff (congrFun h 0).symm
  · intro y hy
    have sum := hy.sum_pair
    have bal' := balanced_pair.mp hy.balanced
    have change := hy.changed
    rw [Ne, funext_iff, Fin.forall_fin_two] at change
    omega

/-- If the column sums differ, swapping the first row makes both sums $2m$. -/
lemma align_columns {b : Board 2} (h₀ : Balanced (b 0)) (h₁ : Balanced (b 1))
    (sum : b 0 0 + b 0 1 + (b 1 0 + b 1 1) = 4 * m) : WinsIn 3 b := by
  by_cases left : b 0 0 + b 1 0 = 2 * m
  · exact (finish_columns left (by omega)).extra
  have pair₀ := balanced_pair.mp h₀
  have pair₁ := balanced_pair.mp h₁
  have diff : b 0 0 ≠ b 0 1 := by omega
  obtain ⟨legal, forced⟩ := forced_swap h₀ diff
  refine .row 0 ⟨0, 1, diff⟩ legal fun y hy => ?_
  obtain ⟨swap₀, swap₁⟩ := forced y hy
  apply finish_columns (m := m) <;> simp [swap₀, swap₁] <;> omega

/-- Two row moves, at most one swap, and two column moves suffice. -/
public theorem win_in_five_with (m : ℕ) (b : Board 2) (sum : total b = 4 * m) :
    WinsIn 5 b := by
  apply balance_rows (k := 3)
  intro c h₀ h₁ s₀ s₁
  apply align_columns (m := m) h₀ h₁
  rw [s₀, s₁]
  simpa only [total, Fin.sum_univ_two] using sum

public theorem win_in_five (b : Board 2) (sum : total b = 40) : WinsIn 5 b :=
  win_in_five_with 10 b sum

/-! ### Zehra's strategy on larger boards -/

/-- The only exceptions to $m$ are $m-1$ at $(r,c)$ and $m+1$ at $(s,d)$. -/
def position (m : ℕ) (r c s d : Fin n) : Board n := fun i j =>
  if i = r ∧ j = c then m - 1 else if i = s ∧ j = d then m + 1 else m

def Separated (m : ℕ) (b : Board n) : Prop :=
  ∃ r c s d, r ≠ s ∧ c ≠ d ∧ b = position m r c s d

lemma Separated.transposed (h : Separated m b) : Separated m (transpose b) := by
  obtain ⟨r, c, s, d, hrs, hcd, rfl⟩ := h
  refine ⟨c, r, d, s, hcd, hrs, ?_⟩
  funext i j
  simp only [transpose, position, and_comm]

lemma Separated.not_equal (h : Separated m b) : ¬ ∃ t, ∀ i j, b i j = t := by
  obtain ⟨r, c, s, d, hrs, _, rfl⟩ := h
  rintro ⟨t, ht⟩
  have eq := (ht r c).trans (ht s d).symm
  simp [position, hrs.symm] at eq

/-- One stone has moved from the first exceptional square to the second. -/
lemma position_total (hm : 0 < m) (r c s d : Fin n) (hrs : r ≠ s) :
    total (position m r c s d) = m * n ^ 2 := by
  have restore (i j : Fin n) :
      position m r c s d i j + (if i = r then if j = c then 1 else 0 else 0) =
        m + (if i = s then if j = d then 1 else 0 else 0) := by
    unfold position
    grind
  have sum := congrArg (fun b : Board n => total b) (funext fun i => funext fun j => restore i j)
  simp [total, Finset.sum_add_distrib, Finset.sum_ite_irrel] at sum
  simpa [total, sq, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using sum

/-- Permuting columns preserves separation. -/
lemma Separated.permute (h : Separated m b) (e : Equiv.Perm (Fin n)) :
    Separated m (fun i j => b i (e j)) := by
  obtain ⟨r, c, s, d, hrs, hcd, rfl⟩ := h
  refine ⟨r, e.symm c, s, e.symm d, hrs, e.symm.injective.ne hcd, ?_⟩
  funext i j
  simp only [position, Equiv.eq_symm_apply]

/-- Swap the exceptional entry with an $m$ in a column containing neither
exception. The two columns agree everywhere outside the chosen row. -/
lemma Separated.reply (sep : Separated m b) (hn : 3 ≤ n) (i : Fin n) (choose : Eligible (b i)) :
    ∃ y, Reply (b i) y ∧ Separated m (update b i y) := by
  obtain ⟨x, hx⟩ : ∃ x, b i x ≠ m := by
    obtain ⟨u, v, h⟩ := choose
    by_contra! all
    exact h ((all u).trans (all v).symm)
  have permute := sep.permute
  obtain ⟨r, c, s, d, hrs, hcd, eq⟩ := sep
  obtain ⟨z, hzc, hzd⟩ := Fin.exists_ne_and_ne_of_two_lt c d hn
  have ordinary (a : Fin n) : b a z = m := by simp [eq, position, hzc, hzd]
  have alone (a : Fin n) (ha : a ≠ i) : b a x = m := by
    simp only [eq, position] at hx ⊢
    grind
  have balanced : Balanced (b i) := by
    intro u v
    simp only [eq, position]
    grind
  let e := Equiv.swap x z
  refine ⟨fun j => b i (e j), ⟨Equiv.sum_comp e (b i), fun u v => balanced (e u) (e v), ?_⟩, ?_⟩
  · intro same
    have h : b i (e x) = b i x := congrFun same x
    rw [show e x = z from Equiv.swap_apply_left _ _, ordinary] at h
    exact hx h.symm
  · have swap : update b i (fun j => b i (e j)) = fun a j => b a (e j) := by
      funext a j
      by_cases ha : a = i
      · simp [ha]
      · rw [update_of_ne ha]
        simp only [e, Equiv.swap_apply_def]
        split_ifs <;> grind
    rw [swap]
    exact permute e

/-- Whatever line Aslı chooses, Zehra can keep the two exceptions separated. -/
lemma Separated.no_win (sep : Separated m b) (hn : 3 ≤ n) : ¬ WinsIn k b := by
  intro win
  induction win with
  | done eq => exact sep.not_equal eq
  | row i choose _ _ ih =>
    obtain ⟨y, hy, keep⟩ := sep.reply hn i choose
    exact ih y hy keep
  | col j choose _ _ ih =>
    obtain ⟨y, hy, keep⟩ := sep.transposed.reply hn j choose
    exact ih y hy keep.transposed

lemma counterexample (hm : 0 < m) (hn : 3 ≤ n) : ¬ AsliWinsWith m n := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have diff : a ≠ b := by simp [a, b]
  have sep : Separated m (position m a a b b) := ⟨a, a, b, b, diff, diff, rfl⟩
  intro win
  obtain ⟨_, strategy⟩ := win _ (position_total hm a a b b diff)
  exact sep.no_win hn strategy

lemma nontrivial_sizes_with (hm : 0 < m) (hn : 2 ≤ n) : AsliWinsWith m n ↔ n = 2 := by
  constructor
  · intro win
    by_contra ne
    exact counterexample hm (by omega : 3 ≤ n) win
  · rintro rfl b sum
    rw [Nat.mul_comm m] at sum
    exact ⟨5, win_in_five_with m b sum⟩

/-- Among boards with at least two rows, exactly the two-by-two board works. -/
public theorem nontrivial_sizes (hn : 2 ≤ n) : AsliWins n ↔ n = 2 :=
  nontrivial_sizes_with (by decide : 0 < 10) hn

/-- For every positive integer average, only sizes one and two guarantee a win. -/
public theorem winning_sizes (hm : 0 < m) (hn : 0 < n) :
    AsliWinsWith m n ↔ n = 1 ∨ n = 2 := by
  by_cases one : n = 1
  · subst n
    refine iff_of_true ?_ (Or.inl rfl)
    intro b _
    exact ⟨0, .done ⟨b 0 0, fun i j => by rw [Subsingleton.elim i 0, Subsingleton.elim j 0]⟩⟩
  rw [nontrivial_sizes_with hm (by omega : 2 ≤ n), or_iff_right one]

public theorem solution (hn : 0 < n) : AsliWins n ↔ n = 1 ∨ n = 2 :=
  winning_sizes (by decide : 0 < 10) hn

end Bariz.Turkey.JTST2025.P2
