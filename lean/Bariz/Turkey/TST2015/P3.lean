module

public import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2015, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1072721p4670800)

## Restatement

For positive integers $n,m$, let $S(n,m)$ be the number of binary strings
of length $n$ in which every block of $m$ consecutive digits contains a zero.
Prove that
$$
S(2015n,n)S(2015m,m)\ge S(2015n,m)S(2015m,n).
$$

## Solution

By symmetry suppose $n<m$, since equality is clear for $n=m$. For fixed
$r\ge1$ write $A_r(j)=S(j,r)$, with $A_r(0)=1$. Of the $2A_r(j)$ strings
obtained by appending one digit, let $D_r(j)$ be the number we must discard.
Such a string has just completed a run of $r$ ones.

We claim that for $j\ge r-1$,
$$
\frac1{2^r}\le\frac{D_r(j)}{A_r(j)}\le\frac1{2^{r-1}}.
$$
For $j=r-1$ only the all-ones string is discarded, so the upper bound is
attained. For $j\ge r$ a discarded string ends with a zero followed by
$r$ ones, with an arbitrary valid prefix of length $j-r$.
Thus $D_r(j)=A_r(j-r)$. Each such prefix has at most $2^r$ valid extensions
to length $j$ and at least $2^{r-1}$, since we may append a zero followed
by any $r-1$ digits. This proves the claim.

Now $2^{m-1}\ge2^n$. If $j<m-1$, then $D_m(j)=0$. Otherwise the bounds
above give the same comparison, so for every $j\ge0$,
$$
\frac{A_m(j+1)}{A_m(j)}=2-\frac{D_m(j)}{A_m(j)}
\ge 2-\frac{D_n(j)}{A_n(j)}=\frac{A_n(j+1)}{A_n(j)}.
$$
Multiplying for $2015n\le j<2015m$ gives the desired inequality. $\square$
-/

namespace Bariz.Turkey.TST2015.P3

open Finset

/-- Strings of length j avoiding m consecutive ones, with fewer than r
initial ones permitted. A zero resets the allowance. -/
@[expose] public def words (m : ℕ) : ℕ → ℕ → Finset (List Bool)
  | _, 0 => ∅
  | 0, _ + 1 => {[]}
  | j + 1, r + 1 =>
    (words m j m).image (false :: ·) ∪ (words m j r).image (true :: ·)

@[expose] public def S (j m : ℕ) := (words m j m).card

private def Starts (r : ℕ) (w : List Bool) : Prop :=
  ∃ t, w = List.replicate r true ++ t

private def Avoids (m : ℕ) (w : List Bool) : Prop := ∀ i, ¬Starts m (w.drop i)

variable {m n j r : ℕ}

private lemma avoids_cons {a : Bool} {w : List Bool} :
    Avoids m (a :: w) ↔ ¬Starts m (a :: w) ∧ Avoids m w := by
  constructor
  · exact fun h => ⟨h 0, fun i => by simpa using h (i + 1)⟩
  · rintro ⟨h, k⟩ (_ | i)
    · exact h
    · simpa using k i

private lemma shorter {w : List Bool} (le : r ≤ m) (h : Starts m w) : Starts r w := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le le
  obtain ⟨t, rfl⟩ := h
  exact ⟨List.replicate s true ++ t, by rw [List.replicate_add, List.append_assoc]⟩

private lemma membership (hm : 0 < m) (le : r ≤ m) (w : List Bool) :
    w ∈ words m j r ↔ w.length = j ∧ ¬Starts r w ∧ Avoids m w := by
  induction j generalizing r w with
  | zero =>
    cases r with
    | zero => simp [words, Starts]
    | succ r =>
      have h : Avoids m [] := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
        simp [Avoids, Starts, List.replicate_succ]
      cases w <;> simp [words, Starts, h, List.replicate_succ]
  | succ j ih =>
    cases r with
    | zero => simp [words, Starts]
    | succ r =>
      cases w with
      | nil => simp [words]
      | cons a w =>
        have p : ¬Starts (r + 1) (a :: w) → ¬Starts m (a :: w) :=
          fun h e => h (shorter le e)
        rw [words, List.length_cons, Nat.succ.injEq, avoids_cons]
        cases a
        · have f : ¬Starts (r + 1) (false :: w) := by simp [Starts, List.replicate_succ]
          have e (h : Avoids m w) : ¬Starts m w := h 0
          simp [ih le_rfl, f, p f]
          tauto
        · have f : Starts (r + 1) (true :: w) ↔ Starts r w := by
            simp [Starts, List.replicate_succ]
          simp [ih (show r ≤ m by omega)]
          tauto

/-- Exactly the strings with no block of m ones occur, each once. -/
public theorem mem_words (hm : 0 < m) (w : List Bool) :
    w ∈ words m j m ↔ w.length = j ∧
      ∀ i t, w.drop i ≠ List.replicate m true ++ t := by
  rw [membership hm le_rfl]
  have h (e : Avoids m w) : ¬Starts m w := e 0
  change _ ↔ w.length = j ∧ _
  constructor
  · exact fun e => ⟨e.1, fun i t eq => e.2.2 i ⟨t, eq⟩⟩
  · rintro ⟨hw, e⟩
    have k : Avoids m w := fun i ⟨t, eq⟩ => e i t eq
    exact ⟨hw, h k, k⟩

private def count (m j r : ℕ) := (words m j r).card

private lemma none (m j : ℕ) : count m j 0 = 0 := by simp [count, words]

private lemma empty (m r : ℕ) : count m 0 (r + 1) = 1 := by simp [count, words]

private lemma split (m j r : ℕ) :
    count m (j + 1) (r + 1) = S j m + count m j r := by
  unfold count S
  rw [words, card_union_of_disjoint, card_image_of_injective, card_image_of_injective]
  · exact fun _ _ e => (List.cons.inj e).2
  · exact fun _ _ e => (List.cons.inj e).2
  · apply disjoint_left.mpr
    rintro w hw hw'
    obtain ⟨_, _, rfl⟩ := mem_image.mp hw
    simp at hw'

private lemma mono (m j : ℕ) : Monotone (count m j) := by
  induction j with
  | zero =>
    apply monotone_nat_of_le_succ
    rintro (_ | r)
    · rw [none]; omega
    · rw [empty, empty]
  | succ j ih =>
    apply monotone_nat_of_le_succ
    rintro (_ | r)
    · rw [none]; omega
    · rw [split, split]
      exact Nat.add_le_add_left (ih (Nat.le_succ _)) _

private lemma positive (hm : 0 < m) (j : ℕ) : 0 < S j m := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  induction j with
  | zero => exact (show 0 < 1 by decide).trans_eq (empty (r + 1) r).symm
  | succ j ih =>
    change 0 < count (r + 1) (j + 1) (r + 1)
    rw [split]
    exact Nat.add_pos_left ih _

-- The difference counts strings attaining the specified initial run.
private def diff (m j r : ℕ) := count m j (r + 1) - count m j r

private lemma advance (m j r : ℕ) : diff m (j + 1) (r + 1) = diff m j r := by
  unfold diff
  rw [split, split, Nat.add_sub_add_left]

private lemma vanishes (m : ℕ) (h : j < r) : diff m j r = 0 := by
  induction j generalizing r with
  | zero =>
    cases r with
    | zero => omega
    | succ r => rw [diff, empty, empty, Nat.sub_self]
  | succ j ih =>
    cases r with
    | zero => omega
    | succ r => rw [advance]; exact ih (by omega)

private lemma losses (m j : ℕ) :
    S (j + 1) (m + 1) + diff (m + 1) j m = 2 * S j (m + 1) := by
  have le := mono (m + 1) j (Nat.le_succ m)
  change count (m + 1) (j + 1) (m + 1) + _ = _
  rw [split, diff]
  change S j (m + 1) + count (m + 1) j m +
    (S j (m + 1) - count (m + 1) j m) = _
  change count (m + 1) j m ≤ S j (m + 1) at le
  omega

private lemma upper (le : r < m) (j : ℕ) :
    2 ^ r * diff m j r ≤ count m j (r + 1) := by
  induction r generalizing j with
  | zero => simp [diff, none]
  | succ r ih =>
    cases j with
    | zero => rw [vanishes m (by omega), Nat.mul_zero]; omega
    | succ j =>
      have cmp : count m j (r + 1) ≤ S j m := mono m j le.le
      rw [advance, split, pow_succ, mul_right_comm]
      have := ih (by omega) j
      omega

private lemma lower (hm : 0 < m) (le : r ≤ j) :
    S j m ≤ 2 ^ (r + 1) * diff m j r := by
  induction r generalizing j with
  | zero =>
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [diff, none, Nat.sub_zero, pow_one]
    cases j with
    | zero =>
      change count _ _ _ ≤ _
      rw [empty, empty]
      decide
    | succ j =>
      rw [split, none, Nat.add_zero]
      exact Nat.le.intro (losses r j)
  | succ r ih =>
    cases j with
    | zero => omega
    | succ j =>
      obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
      rw [advance, pow_succ, mul_right_comm, Nat.mul_comm _ 2]
      exact (Nat.le.intro (losses s j)).trans (Nat.mul_le_mul_left 2 (ih (j := j) (by omega)))

private lemma compare {s : ℕ} (lt : r < s) (j : ℕ) :
    S j (r + 1) * diff (s + 1) j s ≤ S j (s + 1) * diff (r + 1) j r := by
  rcases lt_or_ge j s with h | h
  · rw [vanishes _ h, Nat.mul_zero]
    exact Nat.zero_le _
  have a := lower (m := r + 1) (r := r) (Nat.succ_pos _) (lt.le.trans h)
  have b : 2 ^ (r + 1) * diff (s + 1) j s ≤ S j (s + 1) :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) lt)).trans
      (upper (Nat.lt_succ_self s) j)
  calc
    _ ≤ _ := Nat.mul_le_mul_right _ a
    _ = 2 ^ (r + 1) * diff (s + 1) j s * diff (r + 1) j r := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ b

private lemma growth (hn : 0 < n) (lt : n < m) (j : ℕ) :
    S j m * S (j + 1) n ≤ S j n * S (j + 1) m := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (hn.trans lt).ne'
  linarith only [congrArg (S j (s + 1) * ·) (losses r j),
    congrArg (S j (r + 1) * ·) (losses s j), compare (r := r) (s := s) (by omega) j]

/-- Longer strings favour the larger run bound. -/
public theorem comparison {k l : ℕ} (hn : 0 < n) (hm : n ≤ m) (h : k ≤ l) :
    S k m * S l n ≤ S k n * S l m := by
  rcases hm.eq_or_lt with rfl | lt
  · exact le_rfl
  induction l, h using Nat.le_induction with
  | base => exact (Nat.mul_comm _ _).le
  | succ j _ ih =>
    apply Nat.le_of_mul_le_mul_left _ (positive (hn.trans lt) j)
    calc
      _ = S k m * (S j m * S (j + 1) n) := by ring
      _ ≤ S k m * (S j n * S (j + 1) m) := Nat.mul_le_mul_left _ (growth hn lt j)
      _ = S k m * S j n * S (j + 1) m := by ring
      _ ≤ S k n * S j m * S (j + 1) m := Nat.mul_le_mul_right _ ih
      _ = _ := by ring

public theorem solution (n m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    S (2015 * n) m * S (2015 * m) n ≤ S (2015 * n) n * S (2015 * m) m := by
  rcases le_total n m with le | le
  · exact comparison hn le (Nat.mul_le_mul_left 2015 le)
  · rw [Nat.mul_comm (S (2015 * n) m), Nat.mul_comm (S (2015 * n) n)]
    exact comparison hm le (Nat.mul_le_mul_left 2015 le)

end Bariz.Turkey.TST2015.P3
