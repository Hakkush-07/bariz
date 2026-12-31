module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Akdeniz University Mathematical Olympiad 1997, High School 1, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1191661p5815220)

## Restatement

A real number is written in each square of an infinite chessboard. Each
number is the arithmetic mean of its four neighbors. Must all the numbers
be equal? What if the numbers are bounded below?

## Solution

The answer to the first question is **no**. Number the columns by the
integers and put $i$ in every square of column $i$. Its four neighbors
have values $i-1,i,i,i+1$, whose mean is $i$.

With a lower bound the answer is **yes**. Subtract the bound and add one,
so all entries are positive. Write $f$ for the resulting array, and call
an array satisfying the averaging rule harmonic.

Let $c$ be the largest constant such that the two horizontal neighbors
of each entry $f(P)$ have sum at least $cf(P)$. This is the infimum of
the corresponding ratios, all of which lie between $0$ and $4$. Put
$$
g(P)=f(P+e)+f(P-e)-cf(P),
$$
where $e$ is one step to the right. Then $g$ is nonnegative and harmonic.
In particular, each neighbor of $g(P)$ is at most $4g(P)$.

Suppose $c<2$. Fix $P$ and put $u_n=f(P+ne)+f(P-ne)$. We have
$$
u_1-u_0=g(P)-(2-c)f(P),
$$
and, for $n\ge1$,
$$
u_{n+1}-2u_n+u_{n-1}
=g(P+ne)+g(P-ne)-(2-c)u_n\le 2\cdot4^n g(P).
$$
Inductively $u_{n+1}-u_n\le 4^{n+1}g(P)-(2-c)f(P)$. Summing,
$$
0<u_n\le 2f(P)+4^{n+1}g(P)-n(2-c)f(P).
$$
Choose a fixed $n$ with $n(2-c)>3$. Then $g(P)\ge4^{-n-1}f(P)$ for
every $P$, contradicting the choice of $c$.

Hence the horizontal neighbors have sum at least $2f(P)$. The same
holds vertically, so equality holds in both directions. Every row and
column is now an arithmetic progression, positive in both directions.
Thus each is constant. $\square$
-/

namespace Bariz.Turkey.Akdeniz1997.P1_4

public abbrev Board := ℤ → ℤ → ℝ

@[expose] public def Harmonic (f : Board) : Prop :=
  ∀ i j, f (i + 1) j + f (i - 1) j + f i (j + 1) + f i (j - 1) = 4 * f i j

private def sides (f : Board) (x y : ℤ) := f (x + 1) y + f (x - 1) y

private lemma growth {g : Board} (hg : Harmonic g) (pos : ∀ x y, 0 ≤ g x y)
    (x y : ℤ) (n : ℕ) :
    g (x + n) y ≤ 4 ^ n * g x y ∧ g (x - n) y ≤ 4 ^ n * g x y := by
  induction n with
  | zero => simp
  | succ n ih =>
    have bound (i : ℤ) := hg i y
    rw [Nat.cast_succ, ← add_assoc, ← sub_sub, pow_succ]
    constructor
    · linarith only [bound (x + n), ih.1, pos (x + n - 1) y,
        pos (x + n) (y + 1), pos (x + n) (y - 1)]
    · linarith only [bound (x - n), ih.2, pos (x - n + 1) y,
        pos (x - n) (y + 1), pos (x - n) (y - 1)]

private lemma estimate {f g : Board} {c : ℝ} (pos : ∀ x y, 0 < f x y)
    (hc : c < 2) (hg : Harmonic g) (ng : ∀ x y, 0 ≤ g x y)
    (eq : ∀ x y, g x y = sides f x y - c * f x y) (x y : ℤ) (n : ℕ) :
    n * (2 - c) * f x y ≤ 2 * f x y + 4 ^ n * 4 * g x y := by
  let u (i : ℕ) := f (x + i) y + f (x - i) y
  have u0 : u 0 = 2 * f x y := by simp [u, two_mul]
  have up (i : ℕ) : 0 < u i := add_pos (pos _ _) (pos _ _)
  have step (i : ℕ) : u (i + 1) - u i ≤ 4 ^ i * 4 * g x y - (2 - c) * f x y := by
    induction i with
    | zero =>
      rw [u0, pow_zero]
      change sides f x y - 2 * f x y ≤ _
      linarith only [eq x y, ng x y]
    | succ i ih =>
      have inc : u (i + 1 + 1) - 2 * u (i + 1) + u i =
          g (x + ↑(i + 1)) y + g (x - ↑(i + 1)) y - (2 - c) * u (i + 1) := by
        rw [eq, eq]
        simp only [u, sides, Nat.cast_add, Nat.cast_one, ← add_assoc, ← sub_sub,
          add_sub_cancel_right, sub_add_cancel]
        ring
      have grow := growth hg ng x y (i + 1)
      have nonneg := mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) i) (ng x y)
      rw [pow_succ] at grow ⊢
      linarith only [inc, ih, grow.1, grow.2, nonneg,
        mul_pos (sub_pos.mpr hc) (up (i + 1))]
  have total (i : ℕ) :
      u i + i * (2 - c) * f x y ≤ 2 * f x y + 4 ^ i * 4 * g x y := by
    induction i with
    | zero => rw [u0, pow_zero, Nat.cast_zero]; linarith only [ng x y]
    | succ i ih =>
      rw [Nat.cast_succ, pow_succ]
      linarith only [ih, step i,
        mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) i) (ng x y)]
  exact le_trans (le_add_of_nonneg_left (up n).le) (total n)

private lemma horizontal {f : Board} (hf : Harmonic f) (pos : ∀ x y, 0 < f x y) :
    ∀ x y, 2 * f x y ≤ sides f x y := by
  let S := {c : ℝ | ∀ x y, c * f x y ≤ sides f x y}
  let c := sSup S
  have ne : S.Nonempty := ⟨0, fun x y => by
    rw [zero_mul]; exact (add_pos (pos _ _) (pos _ _)).le⟩
  have ub (x y : ℤ) : ∀ a ∈ S, a ≤ sides f x y / f x y :=
    fun _ ha => (le_div_iff₀ (pos x y)).mpr (ha x y)
  have mem : c ∈ S :=
    fun x y => (le_div_iff₀ (pos x y)).mp (csSup_le ne (ub x y))
  suffices 2 ≤ c from fun x y =>
    (mul_le_mul_of_nonneg_right this (pos x y).le).trans (mem x y)
  by_contra! lt
  let g (x y : ℤ) := sides f x y - c * f x y
  have ng (x y : ℤ) : 0 ≤ g x y := sub_nonneg.mpr (mem x y)
  have hg : Harmonic g := by
    intro x y
    have a := hf (x + 1) y
    have b := hf (x - 1) y
    simp only [g, sides, add_sub_cancel_right, sub_add_cancel] at a b ⊢
    linarith only [a, b, congrArg (c * ·) (hf x y)]
  obtain ⟨n, hn⟩ := exists_nat_gt (3 / (2 - c))
  have large := (div_lt_iff₀ (sub_pos.mpr lt)).mp hn
  have more : c + 1 / (4 ^ n * 4) ∈ S := by
    intro x y
    have e := estimate pos lt hg ng (fun _ _ => rfl) x y n
    unfold g at e
    rw [add_mul, div_mul_eq_mul_div, one_mul, add_comm, ← le_sub_iff_add_le,
      div_le_iff₀ (by positivity)]
    linarith only [e, mul_lt_mul_of_pos_right large (pos x y)]
  have cap : c + 1 / (4 ^ n * 4) ≤ c := le_csSup ⟨_, ub 0 0⟩ more
  exact (lt_add_of_pos_right c (by positivity)).not_ge cap

private lemma progression (u : ℤ → ℝ) (hu : ∀ i, 0 < u i)
    (mean : ∀ i, u (i + 1) + u (i - 1) = 2 * u i) (x : ℤ) : u x = u 0 := by
  let d := u 1 - u 0
  have diff (i : ℤ) : u (i + 1) - u i = d := by
    induction i using Int.induction_on with
    | zero => simp [d]
    | succ n ih =>
      have h := mean (n + 1)
      rw [add_sub_cancel_right] at h
      linarith only [h, ih]
    | pred n ih =>
      rw [sub_add_cancel]
      linarith only [mean (-↑n), ih]
  have linear (i : ℤ) : u i = u 0 + i * d := by
    induction i using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [Int.cast_add, Int.cast_one]
      linarith only [diff n, ih]
    | pred n ih =>
      have h := diff (-↑n - 1)
      rw [sub_add_cancel] at h
      rw [Int.cast_sub, Int.cast_one]
      linarith only [h, ih]
  have zero : d = 0 := by
    rcases lt_trichotomy d 0 with neg | eq | pos
    · obtain ⟨n, hn⟩ := exists_nat_gt (u 0 / -d)
      have h := linear n
      rw [Int.cast_natCast] at h
      linarith only [h, hu n, (div_lt_iff₀ (neg_pos.mpr neg)).mp hn]
    · exact eq
    · obtain ⟨n, hn⟩ := exists_nat_gt (u 0 / d)
      have h := linear (-↑n)
      rw [Int.cast_neg, Int.cast_natCast] at h
      linarith only [h, hu (-↑n), (div_lt_iff₀ pos).mp hn]
  rw [linear, zero, mul_zero, add_zero]

private lemma constant {f : Board} (hf : Harmonic f) (pos : ∀ x y, 0 < f x y)
    (x y : ℤ) : f x y = f 0 0 := by
  have flip : Harmonic (fun i j => f j i) := by
    intro i j
    dsimp
    linarith only [hf j i]
  have sums (i j : ℤ) : f (i + 1) j + f (i - 1) j = 2 * f i j ∧
      f i (j + 1) + f i (j - 1) = 2 * f i j := by
    have h := horizontal hf pos i j
    have v := horizontal flip (fun a b => pos b a) j i
    dsimp [sides] at h v
    constructor <;> linarith only [hf i j, h, v]
  exact (progression (fun i => f i y) (fun i => pos i y) (fun i => (sums i y).1) x).trans
    (progression (f 0) (pos 0) (fun j => (sums 0 j).2) y)

public theorem solution :
    (∃ f : Board, Harmonic f ∧ f 0 0 ≠ f 1 0) ∧
    (∀ f : Board, Harmonic f → (∃ b : ℝ, ∀ x y, b ≤ f x y) → ∀ x y, f x y = f 0 0) := by
  constructor
  · refine ⟨fun i _ => i, ?_, by norm_num⟩
    intro i j
    push_cast
    ring
  · rintro f hf ⟨b, hb⟩ x y
    let g : Board := fun i j => f i j - b + 1
    have pos (i j : ℤ) : 0 < g i j := by dsimp [g]; linarith [hb i j]
    have hg : Harmonic g := by
      intro i j
      dsimp [g]
      linarith only [hf i j]
    have h := constant hg pos x y
    dsimp [g] at h
    linarith

end Bariz.Turkey.Akdeniz1997.P1_4
