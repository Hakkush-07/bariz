module

public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Akdeniz University Mathematical Olympiad 1999, High School 3, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1192263p5820091)

## Restatement

There are $n$ circles of radius $1$ inside a square of side $100$. Every
line segment of length $10$ contained in the square meets at least one
of the circles. Prove that $n\ge416$.

## Solution

We will draw $416$ segments so that the distance between any two of them
is greater than $2$. A unit circle can then meet at most one of them.

Take the square $[0,100]^2$. On each of the $50$ horizontal lines
$y=2.03i$, $0\le i<50$, draw eight segments of length $10$, starting at
$x=2.2+12.2j$, $0\le j<8$, and going to the right. The last segment
ends at $x=97.6$. Thus the gaps between successive segments, as well as
the margins on the left and right, are greater than $2$.

This gives $400$ segments. On each of the two vertical sides draw eight
more segments of length $10$, starting at $y=12.2j$ and going upwards.
These too are separated as required. $\square$
-/

namespace Bariz.Turkey.Akdeniz1999.P3_4

public abbrev Point := ℝ × ℝ

@[expose] public def inside (p : Point) : Prop :=
  0 ≤ p.1 ∧ p.1 ≤ 100 ∧ 0 ≤ p.2 ∧ p.2 ≤ 100

/-- A segment runs from p to p + 10v, where v is a unit vector. -/
@[expose] public def atTime (p v : Point) (t : ℝ) : Point := (p.1 + t * v.1, p.2 + t * v.2)

@[expose] public def onCircle (c p : Point) : Prop :=
  (p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2 = 1

@[expose] public def Covers {n : ℕ} (c : Fin n → Point) : Prop :=
  ∀ p v : Point, inside p → inside (atTime p v 10) → v.1 ^ 2 + v.2 ^ 2 = 1 →
    ∃ i : Fin n, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 10 ∧ onCircle (c i) (atTime p v t)

private abbrev Index := Fin 52 × Fin 8

private noncomputable def start (a : Index) : Point :=
  if a.1.val < 50 then (2.2 + 12.2 * a.2.val, 2.03 * a.1.val)
  else (if a.1.val = 50 then 0 else 100, 12.2 * a.2.val)

private noncomputable def direction (a : Index) : Point :=
  if a.1.val < 50 then (1, 0) else (0, 1)

private lemma legal (a : Index) :
    inside (start a) ∧ inside (atTime (start a) (direction a) 10) ∧
    (direction a).1 ^ 2 + (direction a).2 ^ 2 = 1 := by
  have hj : (a.2.val : ℝ) ≤ 7 := by exact_mod_cast (show a.2.val ≤ 7 by omega)
  have hj' : 0 ≤ (a.2.val : ℝ) := Nat.cast_nonneg _
  have hi' : 0 ≤ (a.1.val : ℝ) := Nat.cast_nonneg _
  by_cases h : a.1.val < 50
  · have hi : (a.1.val : ℝ) ≤ 49 := by exact_mod_cast (show a.1.val ≤ 49 by omega)
    norm_num [inside, start, direction, atTime, h]
    repeat' first | constructor | linarith
  · by_cases e : a.1.val = 50 <;> norm_num [inside, start, direction, atTime, h, e]
    all_goals repeat' first | constructor | linarith

private lemma close {c p q : Point} (a : onCircle c p) (b : onCircle c q) :
    p.1 ≤ q.1 + 2 ∧ q.1 ≤ p.1 + 2 ∧ p.2 ≤ q.2 + 2 ∧ q.2 ≤ p.2 + 2 := by
  have near {x : Point} (h : onCircle c x) :
      x.1 ≤ c.1 + 1 ∧ c.1 ≤ x.1 + 1 ∧ x.2 ≤ c.2 + 1 ∧ c.2 ≤ x.2 + 1 := by
    unfold onCircle at h
    constructor
    · nlinarith [sq_nonneg (x.2 - c.2), sq_nonneg (x.1 - c.1 - 1)]
    constructor
    · nlinarith [sq_nonneg (x.2 - c.2), sq_nonneg (x.1 - c.1 + 1)]
    constructor
    · nlinarith [sq_nonneg (x.1 - c.1), sq_nonneg (x.2 - c.2 - 1)]
    · nlinarith [sq_nonneg (x.1 - c.1), sq_nonneg (x.2 - c.2 + 1)]
  obtain ⟨a₁, a₂, a₃, a₄⟩ := near a
  obtain ⟨b₁, b₂, b₃, b₄⟩ := near b
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma same_index {i j : ℕ} (h : (i : ℝ) < j + 1) (k : (j : ℝ) < i + 1) : i = j := by
  have : i < j + 1 := by exact_mod_cast h
  have : j < i + 1 := by exact_mod_cast k
  omega

private lemma separate {a b : Index} {c : Point} {s t : ℝ}
    (hs : 0 ≤ s) (hs' : s ≤ 10) (ht : 0 ≤ t) (ht' : t ≤ 10)
    (ha : onCircle c (atTime (start a) (direction a) s))
    (hb : onCircle c (atTime (start b) (direction b) t)) : a = b := by
  obtain ⟨x, y, u, v⟩ := close ha hb
  have hor (z : Index) : 0 ≤ (z.2.val : ℝ) ∧ (z.2.val : ℝ) ≤ 7 :=
    ⟨Nat.cast_nonneg _, by exact_mod_cast (show z.2.val ≤ 7 by omega)⟩
  obtain ⟨aj, aj'⟩ := hor a
  obtain ⟨bj, bj'⟩ := hor b
  by_cases r : a.1.val < 50 <;> by_cases w : b.1.val < 50 <;>
    simp only [atTime, direction, start, r, w, ite_true, ite_false, mul_one, mul_zero,
      add_zero] at x y u v
  · exact Prod.ext (Fin.ext (same_index (by linarith) (by linarith)))
      (Fin.ext (same_index (by linarith) (by linarith)))
  · split_ifs at x y <;> linarith
  · split_ifs at x y <;> linarith
  · have eq : a.1.val = b.1.val := by
      split_ifs at x y <;> first | omega | linarith
    exact Prod.ext (Fin.ext eq) (Fin.ext (same_index (by linarith) (by linarith)))

public theorem solution {n : ℕ} (c : Fin n → Point) (cover : Covers c) : 416 ≤ n := by
  have hit (a : Index) := cover _ _ (legal a).1 (legal a).2.1 (legal a).2.2
  choose f t ht hu he using hit
  have inj : Function.Injective f := by
    intro a b hab
    exact separate (ht a) (hu a) (ht b) (hu b) (he a) (hab.symm ▸ he b)
  simpa [Index, Fintype.card_prod] using Fintype.card_le_of_injective f inj

end Bariz.Turkey.Akdeniz1999.P3_4
