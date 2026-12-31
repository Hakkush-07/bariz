module

public import Mathlib.Data.Int.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2026, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3804581p37635566)

## Restatement

Let $a_1,a_2,\ldots$ be an infinite sequence of integers. For every $n\ge1$,
the number $a_{n+34}$ is a root of the polynomial
$$
P_n(x)=a_{n+33}x^{33}+\cdots+a_{n+1}x+a_n.
$$
Given that $2026$ occurs in the sequence, find all possible values of $a_1$.

## Solution

**Answer.** $a_1\in\{-1,0,2026\}$.

**Claim 1.** For every $n$, we have $|a_{n+34}|=|a_n|$.

*Proof.* The given equation implies $a_{n+34}\mid a_n$. Within each residue class
modulo $34$, the first nonzero term bounds the absolute values of all later terms.
Thus the sequence is bounded.

Consider the blocks of $34$ terms starting at $n+68k$, $k=0,1,\ldots$. Two such blocks
must coincide. Since any $34$ consecutive terms determine the preceding one, we may
shift both blocks backwards until the first starts at $n$. Thus $a_n$ occurs again in
the same residue class, proving the claim by divisibility. $\square$

Let $M=\max_i |a_i|\ge2026$. For a block $a_n,\ldots,a_{n+33}$ with root $x=a_{n+34}$,
put
$$c_j=a_{n+j}+xa_{n+j+1}+\cdots+x^{33-j}a_{n+33} \quad (0\le j\le33)$$
and $c_{34}=0$. We have $c_0=0$ and $c_j=a_{n+j}+xc_{j+1}$.

**Claim 2.** If $|x|=M$, the block consists of zeros and consecutive pairs $(b,u)$
with $|u|=1$ and $b+xu=0$.

*Proof.* Whenever $|x|\ge M-1$, induction gives $|c_j|\le1$, since
$$|c_{j+1}|\le\frac{M+1}{M-1}<2.$$
In particular $|a_{n+33}|\le1$. By Claim 1, any term of absolute value at least $M-1$
must therefore be preceded by a term of absolute value at most $1$, whenever a
preceding term exists.

Now let $|x|=M$. If $c_{j+1}\ne0$, then $|a_{n+j}|\ge M-1$. Hence no two consecutive
$c_j$ are nonzero. Each nonzero $c_{j+1}=u$ therefore gives the pair $(-xu,u)$, and
the remaining coefficients vanish. $\square$

**Claim 3.** If $|a_n|=M$ and $x=a_{n+34}$, then $a_{n+68}=x$.

*Proof.* Each entry $b$ of absolute value $M$ in this block starts a pair $(b,u)$. The
block starting at $b$ also has a root of absolute value $M$ by Claim 1. Applying Claim
2 again to the same pair, its root must be $-b/u=x$.

Consider the block starting at $n+1$. Its root has absolute value $1$, since
$|a_{n+1}|=1$. Its last coefficient is $x$, so some term among
$a_{n+1},\ldots,a_{n+33}$ has absolute value greater than $1$, as $M>33$. By Claim 2
this term has absolute value $M$. The block starting there has root $x$ and contains
$a_{n+34}$. Applying the preceding observation to this entry gives $a_{n+68}=x$.
$\square$

Thus all the successive blocks of length $34$ starting at $n$ have root $x$. Every
entry of absolute value $M$ in one block gives $x$ in the corresponding position of
the next. Hence, from the second block on, every nonzero pair is $(x,-1)$. By the
recurrence of terms proved in Claim 1, this holds for the entire sequence. Since
$2026$ occurs, we have $x=2026$.

Conversely, repeat the block $2026,-1,0,2026,-1$ followed by $29$ zeros. For a root
$2026$ the two pairs cancel separately, and for a root $0$ the constant coefficient
vanishes. For a root $-1$ the two copies of each nonzero coefficient occur an odd
distance apart and cancel. Taking cyclic shifts realizes all three values. $\square$
-/

open Finset

namespace Bariz.Turkey.TST2026.P1

/-- Horner evaluation of the polynomial with k coefficients starting at n.
We number the terms from zero. -/
@[expose] public def block (a : ℕ → ℤ) (n : ℕ) : ℕ → ℤ → ℤ
  | 0, _ => 0
  | k + 1, x => a n + x * block a (n + 1) k x

@[expose] public def Valid (a : ℕ → ℤ) := ∀ n, block a n 34 (a (n + 34)) = 0

variable {a : ℕ → ℤ} {M x : ℤ} {i j n : ℕ}

lemma divides (h : Valid a) (n : ℕ) : a (n + 34) ∣ a n := by
  have e := h n
  rw [block] at e
  exact ⟨-block a (n + 1) 33 (a (n + 34)), by
    rw [mul_neg]; exact eq_neg_of_add_eq_zero_left e⟩

lemma later (h : Valid a) (n k : ℕ) : a (n + 34 * k) ∣ a n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, ← add_assoc]
    exact (divides h _).trans ih

/-- Along a residue class the first nonzero term bounds all later terms. -/
lemma bounded (h : Valid a) (n : ℕ) : ∃ b : ℤ, ∀ k : ℕ, |a (n + 34 * k)| ≤ b := by
  by_cases nz : ∃ j : ℕ, a (n + 34 * j) ≠ 0
  · let j := Nat.find nz
    refine ⟨|a (n + 34 * j)|, fun k => ?_⟩
    by_cases e : a (n + 34 * k) = 0
    · rw [e, abs_zero]
      exact abs_nonneg _
    have le : j ≤ k := Nat.find_min' nz e
    have dvd := later h (n + 34 * j) (k - j)
    rw [show n + 34 * j + 34 * (k - j) = n + 34 * k by omega] at dvd
    rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]
    exact Nat.cast_le.mpr (Int.natAbs_le_of_dvd_ne_zero dvd (Nat.find_spec nz))
  · push Not at nz
    exact ⟨0, by simp [nz]⟩

/-- Knowing the next 34 terms determines the preceding term uniquely. -/
lemma previous (h : Valid a) (eq : ∀ k < 34, a (i + 1 + k) = a (j + 1 + k)) :
    a i = a j := by
  have agree (r s l : ℕ) (x : ℤ) (e : ∀ k < l, a (r + k) = a (s + k)) :
      block a r l x = block a s l x := by
    induction l generalizing r s with
    | zero => rfl
    | succ l ih =>
      rw [block, block, show a r = a s from e 0 (by omega)]
      rw [ih (r + 1) (s + 1) (by
        intro k hk
        rw [add_assoc, add_assoc]
        exact e _ (by omega))]
  have hi := h i
  have hj := h j
  rw [block, show a (i + 34) = a (j + 34) from eq 33 (by decide),
    agree _ (j + 1) 33 _ (fun k hk => eq k (by omega))] at hi
  rw [block] at hj
  exact add_right_cancel (hi.trans hj.symm)

/-- Among the blocks beginning at n + 68k two coincide. Propagate the
equality backwards until the first block starts at n. -/
lemma returns (h : Valid a) (n : ℕ) : ∃ k : ℕ, 2 ≤ k ∧ a (n + 34 * k) = a n := by
  choose b hb using bounded h
  let f (j : ℕ) (r : Fin 34) : Set.Icc (-b (n + r)) (b (n + r)) :=
    ⟨a (n + 68 * j + r), by
      rw [show n + 68 * j + r = n + r.val + 34 * (2 * j) by omega]
      exact abs_le.mp (hb _ _)⟩
  obtain ⟨i, j, ne, eq⟩ := Finite.exists_ne_map_eq_of_infinite f
  wlog lt : i < j generalizing i j
  · exact this j i ne.symm eq.symm (by omega)
  have back (s : ℕ) (hs : s ≤ 68 * i) :
      ∀ k < 34, a (n + (68 * i - s) + k) = a (n + (68 * j - s) + k) := by
    induction s with
    | zero => exact fun k hk => congrArg Subtype.val (congrFun eq ⟨k, hk⟩)
    | succ s ih =>
      intro k hk
      cases k with
      | zero =>
        apply previous h
        intro r hr
        rw [show n + (68 * i - (s + 1)) + 0 + 1 = n + (68 * i - s) by omega,
          show n + (68 * j - (s + 1)) + 0 + 1 = n + (68 * j - s) by omega]
        exact ih (by omega) r hr
      | succ k =>
        rw [show n + (68 * i - (s + 1)) + k.succ = n + (68 * i - s) + k by omega,
          show n + (68 * j - (s + 1)) + k.succ = n + (68 * j - s) + k by omega]
        exact ih (by omega) k (by omega)
  refine ⟨2 * (j - i), by omega, ?_⟩
  have e := back (68 * i) le_rfl 0 (by decide)
  rw [Nat.sub_self, add_zero, add_zero, add_zero] at e
  rw [show 34 * (2 * (j - i)) = 68 * j - 68 * i by omega, e]

lemma repeat_abs (h : Valid a) (n : ℕ) : |a (n + 34)| = |a n| := by
  obtain ⟨k, hk, e⟩ := returns h n
  have hd := later h (n + 34) (k - 1)
  rw [show n + 34 + 34 * (k - 1) = n + 34 * k by omega, e] at hd
  rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs,
    Nat.dvd_antisymm (Int.natAbs_dvd_natAbs.mpr (divides h n)) (Int.natAbs_dvd_natAbs.mpr hd)]

/-- A Horner tail after removing j low coefficients. -/
def carry (a : ℕ → ℤ) (i j : ℕ) := block a (i + j) (34 - j) (a (i + 34))

lemma digit (lt : j < 34) :
    carry a i j = a (i + j) + a (i + 34) * carry a i (j + 1) := by
  unfold carry
  rw [show 34 - j = 34 - (j + 1) + 1 by omega, block, add_assoc]

lemma start (h : Valid a) (i : ℕ) : carry a i 0 = 0 := h i

structure Peak (a : ℕ → ℤ) (M : ℤ) : Prop where
  valid : Valid a
  big : 2026 ≤ M
  bound : ∀ n, |a n| ≤ M

variable (p : Peak a M)
include p

/-- For roots of size at least M-1 the carries are all 0 or ±1. -/
lemma small (large : M - 1 ≤ |a i|) (j : ℕ) : |carry a i j| ≤ 1 := by
  induction j with
  | zero => rw [start p.valid, abs_zero]; decide
  | succ j ih =>
    by_cases lt : j < 34
    · have e := digit (a := a) (i := i) lt
      have le := abs_sub_le (carry a i j) 0 (a (i + j))
      rw [sub_zero, zero_sub, abs_neg, show carry a i j - a (i + j) =
        a (i + 34) * carry a i (j + 1) by linarith, abs_mul, repeat_abs p.valid] at le
      by_contra! contra
      have hh : 2 ≤ |carry a i (j + 1)| := by omega
      nlinarith [p.big, p.bound (i + j)]
    · unfold carry
      rw [Nat.sub_eq_zero_of_le (by omega : 34 ≤ j.succ), block, abs_zero]
      decide

lemma before_large (large : M - 1 ≤ |a (n + 1)|) : |a n| ≤ 1 := by
  have le := small p large 33
  rw [carry, show 34 - 33 = 1 by decide, block, block, mul_zero, add_zero,
    show n + 1 + 33 = n + 34 by omega, repeat_abs p.valid] at le
  exact le

lemma large_digit (peak : |a i| = M) (lt : j < 34) (nz : carry a i (j + 1) ≠ 0) :
    M - 1 ≤ |a (i + j)| := by
  have sm := small p (i := i) (by omega) j
  have sn := small p (i := i) (by omega) (j + 1)
  have eq := digit (a := a) (i := i) lt
  have unit : |carry a i (j + 1)| = 1 := by rw [Int.abs_eq_natAbs] at *; omega
  have le := abs_sub_le (carry a i j) 0 (a (i + j))
  rw [sub_zero, zero_sub, abs_neg, show carry a i j - a (i + j) =
    a (i + 34) * carry a i (j + 1) by linarith, abs_mul, unit, mul_one,
    repeat_abs p.valid, peak] at le
  linarith

/-- A nonzero carry must be isolated, since adjacent large entries are
impossible. Thus every entry of size greater than one starts a pair
whose two terms cancel at the root. -/
lemma pair (peak : |a i| = M) (lt : j < 34) (large : 1 < |a (i + j)|) :
    |a (i + j)| = M ∧ |a (i + j + 1)| = 1 ∧
      a (i + j) + a (i + 34) * a (i + j + 1) = 0 := by
  have sm (r : ℕ) := small p (i := i) (by omega) r
  have eq := digit (a := a) (i := i) lt
  have nz : carry a i (j + 1) ≠ 0 := by
    intro z
    rw [z, mul_zero, add_zero] at eq
    exact large.not_ge (eq ▸ sm j)
  have high := large_digit p peak lt nz
  have zero : carry a i j = 0 := by
    cases j with
    | zero => exact start p.valid i
    | succ j =>
      by_contra e
      have low := before_large p (n := i + j) (by rwa [add_assoc])
      linarith [large_digit p peak (by omega : j < 34) e, p.big]
  have lt' : j + 1 < 34 := by
    by_contra! ge
    apply nz
    unfold carry
    rw [Nat.sub_eq_zero_of_le ge, block]
  have next := digit (a := a) (i := i) lt'
  have z : carry a i (j + 1 + 1) = 0 := by
    by_contra e
    have big := large_digit p peak lt' e
    rw [← add_assoc] at big
    exact large.not_ge (before_large p big)
  rw [z, mul_zero, add_zero, ← add_assoc] at next
  have unit : |a (i + j + 1)| = 1 := by
    rw [← next]
    have b := sm (j + 1)
    rw [Int.abs_eq_natAbs] at b ⊢
    omega
  rw [zero, next] at eq
  refine ⟨?_, unit, eq.symm⟩
  rw [eq_neg_of_add_eq_zero_left eq.symm, abs_neg, abs_mul, unit, mul_one,
    repeat_abs p.valid, peak]

lemma same_root (peak : |a i| = M) (lt : j < 34) (large : 1 < |a (i + j)|) :
    a (i + j + 34) = a (i + 34) := by
  obtain ⟨m, unit, eq⟩ := pair p peak lt large
  have other := (pair p m (by decide : 0 < 34) large).2.2
  have ne : a (i + j + 1) ≠ 0 := by intro z; rw [z, abs_zero] at unit; contradiction
  apply mul_right_cancel₀ ne
  exact add_left_cancel (other.trans eq.symm)

omit p in
lemma last_bound {l : ℕ} (unit : |x| = 1)
    (low : ∀ j < l, |a (n + j)| ≤ 1) :
    |a (n + l)| ≤ |block a n (l + 1) x| + l := by
  induction l generalizing n with
  | zero => simp [block]
  | succ l ih =>
    have le := ih (n := n + 1) (by
      intro j hj
      rw [add_assoc]
      exact low _ (by omega))
    have tri := abs_sub_le (block a n (l + 1 + 1) x) 0 (a n)
    rw [sub_zero, zero_sub, abs_neg, block, add_sub_cancel_left, abs_mul, unit, one_mul] at tri
    rw [show n + l.succ = n + 1 + l by omega, Nat.cast_succ, block]
    have := low 0 (by omega)
    rw [add_zero] at this
    omega

/-- A second large entry is needed to cancel the last coefficient in
the next window, whose root has absolute value one. Its window overlaps
both consecutive blocks and fixes the sign of the next peak. -/
lemma next_peak (peak : |a i| = M) : a (i + 34 + 34) = a (i + 34) := by
  have unit := (pair p peak (by decide : 0 < 34) (by
    rw [add_zero, peak]; linarith [p.big])).2.1
  have another : ∃ j < 33, 1 < |a (i + 1 + j)| := by
    by_contra! h
    have u : |a (i + 1 + 34)| = 1 := (repeat_abs p.valid _).trans unit
    have le := last_bound u h
    rw [show i + 1 + 33 = i + 34 by omega, repeat_abs p.valid, peak,
      show 33 + 1 = 34 by decide, p.valid (i + 1), abs_zero] at le
    have := p.big
    omega
  obtain ⟨j, hj, large⟩ := another
  rw [add_assoc] at large
  have m := (pair p peak (by omega : 1 + j < 34) large).1
  have k : i + (1 + j) + (33 - j) = i + 34 := by omega
  have e := same_root p m (by omega : 33 - j < 34)
    (by rw [k, repeat_abs p.valid, peak]; linarith [p.big])
  rw [k] at e
  exact e.trans (same_root p peak (by omega) large)

lemma choices (peak : |a i| = M) (lt : j < 34) :
    a (i + 34 + j) = 0 ∨ a (i + 34 + j) = -1 ∨ a (i + 34 + j) = a (i + 34) := by
  have shift (k : ℕ) : i + 34 + k = i + k + 34 := by omega
  by_cases big : 1 < |a (i + j)|
  · rw [shift]
    exact .inr (.inr (same_root p peak lt big))
  have peak' := (repeat_abs p.valid i).trans peak
  have eq := digit (a := a) (i := i + 34) lt
  have z : carry a (i + 34) (j + 1) = 0 := by
    by_contra e
    have le := large_digit p peak' lt e
    rw [shift, repeat_abs p.valid] at le
    linarith [p.big]
  rw [z, mul_zero, add_zero] at eq
  by_cases zero : carry a (i + 34) j = 0
  · exact .inl (eq.symm.trans zero)
  cases j with
  | zero => exact (zero (start p.valid _)).elim
  | succ j =>
    have high := large_digit p peak' (by omega : j < 34) zero
    have e := (pair p peak' (by omega : j < 34) (by linarith [p.big])).2.2
    rw [next_peak p peak, add_assoc (i + 34) j 1] at e
    rw [shift, repeat_abs p.valid] at high
    rw [shift j, same_root p peak (by omega) (by linarith [p.big])] at e
    have ne : a (i + 34) ≠ 0 := by
      intro he
      rw [he, abs_zero] at peak'
      linarith [p.big]
    exact .inr (.inl (mul_left_cancel₀ ne (by rw [mul_neg_one]; linarith)))

lemma all_later (peak : |a i| = M) (k : ℕ) :
    a (i + 34 + k) = 0 ∨ a (i + 34 + k) = -1 ∨ a (i + 34 + k) = a (i + 34) := by
  induction k using Nat.strong_induction_on generalizing i with
  | ind k ih =>
    by_cases lt : k < 34
    · exact choices p peak lt
    have e := ih (k - 34) (by omega) ((repeat_abs p.valid _).trans peak)
    rw [show i + 34 + 34 + (k - 34) = i + 34 + k by omega, next_peak p peak] at e
    exact e

omit p in
lemma necessary (h : Valid a) (occurs : ∃ n, a n = 2026) :
    a 0 = 0 ∨ a 0 = -1 ∨ a 0 = 2026 := by
  obtain ⟨i, hi, best⟩ := exists_max_image (range 34) (fun k => |a k|)
    (nonempty_range_iff.mpr (by decide))
  rw [mem_range] at hi
  have bound (n : ℕ) : |a n| ≤ |a i| := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases lt : n < 34
      · exact best _ (mem_range.mpr lt)
      rw [← Nat.sub_add_cancel (by omega : 34 ≤ n), repeat_abs h]
      exact ih _ (by omega)
  obtain ⟨n, hn⟩ := occurs
  have pm : Peak a |a i| := ⟨h, by simpa [hn] using bound n, bound⟩
  have all (j : ℕ) : a j = 0 ∨ a j = -1 ∨ a j = a (i + 34) := by
    obtain ⟨k, hk, e⟩ := returns h j
    have out := all_later pm (i := i) rfl (j + 34 * k - (i + 34))
    rwa [Nat.add_sub_cancel' (by omega), e] at out
  have eq := all n
  rw [hn] at eq
  have root : a (i + 34) = 2026 := by omega
  rw [← root]
  exact all 0

/-- Repeat two pairs, three positions apart, padding with zeros. -/
def exampleSeq (n : ℕ) : ℤ :=
  match n % 34 with
  | 0 | 3 => 2026
  | 1 | 4 => -1
  | _ => 0

omit p in
lemma example_valid : Valid exampleSeq := by
  have periodic (i j : ℕ) (h : i % 34 = j % 34) (l : ℕ) (x : ℤ) :
      block exampleSeq i l x = block exampleSeq j l x := by
    induction l generalizing i j with
    | zero => rfl
    | succ l ih =>
      rw [block, block, ih (i + 1) (j + 1) (by omega)]
      unfold exampleSeq
      rw [h]
  have check : ∀ i : Fin 34, block exampleSeq i 34 (exampleSeq i) = 0 := by decide +kernel
  intro n
  rw [periodic n (n % 34) (by omega), show exampleSeq (n + 34) = exampleSeq (n % 34) by
    unfold exampleSeq; simp]
  exact check ⟨n % 34, by omega⟩

omit p in
public theorem solution (v : ℤ) :
    (∃ a : ℕ → ℤ, Valid a ∧ (∃ n, a n = 2026) ∧ a 0 = v) ↔
      v = 0 ∨ v = -1 ∨ v = 2026 := by
  constructor
  · rintro ⟨a, h, occ, rfl⟩
    exact necessary h occ
  intro hv
  obtain ⟨r, hr, e⟩ : ∃ r ≤ 3, exampleSeq r = v := by
    rcases hv with rfl | rfl | rfl
    · exact ⟨2, by decide, rfl⟩
    · exact ⟨1, by decide, rfl⟩
    · exact ⟨0, by decide, rfl⟩
  refine ⟨fun n => exampleSeq (r + n), ?_, ⟨3 - r, ?_⟩, e⟩
  · have shift (n k : ℕ) (x : ℤ) :
        block (fun i => exampleSeq (r + i)) n k x = block exampleSeq (r + n) k x := by
      induction k generalizing n with
      | zero => rfl
      | succ k ih => rw [block, block, ih, add_assoc]
    intro n
    dsimp only
    rw [shift, ← add_assoc]
    exact example_valid _
  · dsimp only
    rw [Nat.add_sub_cancel' hr]
    rfl

end Bariz.Turkey.TST2026.P1
