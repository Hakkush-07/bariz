module

public import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Linarith

/-!
# Turkey Team Selection Test 2000, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h396241p2203315)

## Restatement

Let $P(t)=t+1$ and $Q(t)=t^2+1$. A sequence of pairs starts at
$(x_1,y_1)=(1,3)$ and at each step we may choose either
$$
(x_{k+1},y_{k+1})=(P(x_k),Q(y_k))
\quad\text{or}\quad
(Q(x_k),P(y_k)).
$$
A positive integer $n$ is nice if some such sequence has $x_n=y_n$.
Determine all nice integers.

## Solution

The initial steps $(1,3)\to(2,4)\to(5,5)$ show that $3$ is nice.
Neither $1$ nor $2$ works, since the only other possible second pair
is $(2,10)$.

Suppose the coordinates agree at step $k+1$ with $k\ge3$. At step $k$
one coordinate must be the square $a^2$ of the other. Both coordinates
increase by at least $1$ each time, so $a\ge k$.

The coordinate equal to $a^2$ cannot have used $P$ exclusively, since
then it would be at most $k+2<k^2$. Consider the last application of $Q$
that produced this coordinate, and let $b$ be its input. All later steps
up to step $k$ added $1$, so
$$
a^2=b^2+r,\qquad 1\le r<k.
$$
But then $a>b$ and $r=(a-b)(a+b)\ge a\ge k$, a contradiction.
Thus only $3$ is nice. $\square$
-/

namespace Bariz.Turkey.TST2000.P3

public def Nice (n : ℕ) : Prop :=
  0 < n ∧ ∃ x y : ℕ → ℕ, x 1 = 1 ∧ y 1 = 3 ∧
    (∀ k, 0 < k → (x (k + 1) = x k + 1 ∧ y (k + 1) = y k ^ 2 + 1) ∨
      (x (k + 1) = x k ^ 2 + 1 ∧ y (k + 1) = y k + 1)) ∧ x n = y n

private lemma shape (x : ℕ → ℕ) (lo : 1 ≤ x 1) (hi : x 1 ≤ 3)
    (step : ∀ k, 0 < k → x (k + 1) = x k + 1 ∨ x (k + 1) = x k ^ 2 + 1)
    (k : ℕ) (hk : 0 < k) :
    k ≤ x k ∧ (x k ≤ k + 2 ∨ ∃ b r, 0 < r ∧ r < k ∧ x k = b ^ 2 + r) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : k = 0
    · subst k
      exact ⟨lo, .inl hi⟩
    obtain ⟨lb, form⟩ := ih (by omega)
    rcases step k (by omega) with e | e
    · refine ⟨by omega, ?_⟩
      rcases form with u | ⟨b, r, _, _, _⟩
      · exact .inl (by omega)
      · exact .inr ⟨b, r + 1, by omega, by omega, by omega⟩
    · exact ⟨by nlinarith, .inr ⟨x k, 1, by decide, by omega, e⟩⟩

private lemma gap {k x a : ℕ} (hk : 3 ≤ k) (ha : k ≤ a)
    (form : x ≤ k + 2 ∨ ∃ b r, 0 < r ∧ r < k ∧ x = b ^ 2 + r) : x ≠ a ^ 2 := by
  intro h
  rcases form with u | ⟨b, r, hr, lt, e⟩
  · nlinarith
  · have ba : b < a := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp (by omega)
    nlinarith

public theorem solution (n : ℕ) : Nice n ↔ n = 3 := by
  constructor
  · rintro ⟨hn, x, y, hx, hy, step, eq⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    change x (k + 1) = y (k + 1) at eq
    by_cases h : k < 3
    · rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
      · change x 1 = y 1 at eq
        omega
      · have := step 1 (by decide)
        rw [hx, hy] at this
        omega
      · rfl
    obtain ⟨lx, fx⟩ := shape x (by omega) (by omega)
      (fun i hi ↦ (step i hi).imp And.left And.left) k (by omega)
    obtain ⟨ly, fy⟩ := shape y (by omega) (by omega)
      (fun i hi ↦ (step i hi).symm.imp And.right And.right) k (by omega)
    have := gap (by omega : 3 ≤ k) lx fy
    have := gap (by omega : 3 ≤ k) ly fx
    have := step k (by omega)
    omega
  · rintro rfl
    exact ⟨by decide, Nat.rec 0 (fun _ a ↦ a ^ 2 + 1), fun i ↦ i + 2, rfl, rfl,
      fun _ _ ↦ .inr ⟨rfl, rfl⟩, rfl⟩

end Bariz.Turkey.TST2000.P3
