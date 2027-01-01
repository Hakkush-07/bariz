module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Bounds.Defs
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2006, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h87125p508187)

## Restatement

Let $x_1$ be a positive integer and define
$$
x_{n+1}=x_1^2+\cdots+x_n^2
$$
for all $n\ge1$. Find the smallest $x_1$ such that $2006\mid x_{2006}$.

## Solution

The first two steps give $x_2=x_1^2$ and $x_3=x_1^2(x_1^2+1)$.
For $n\ge2$ we have $x_{n+1}=x_n(x_n+1)$. The factor $x_{n+1}+1$
is relatively prime to $2006=2\cdot17\cdot59$. Indeed,
$x_n^2+x_n+1$ is odd, and modulo $17$ or $59$ a root would be a nontrivial
cube root of unity, impossible since neither $16$ nor $58$ is divisible by $3$.
Thus it is necessary and sufficient that $2006\mid x_3$.

The factor $2$ always divides $x_3$. Since $-1$ is not a square modulo $59$,
we need $59\mid x_1$. Modulo $17$ we need $x_1\equiv 0,4$ or $-4$.
Writing $x_1=59k$ gives $k\equiv0,8$ or $9\pmod{17}$, so the least
positive choice gives $x_1=59\cdot8=\boxed{472}$. $\square$
-/

namespace Bariz.Turkey.TST2006.P4

open Finset

public def Works (a : ℕ) : Prop :=
  ∃ x : ℕ → ℕ, x 1 = a ∧ (∀ n : ℕ, 0 < n → x (n + 1) = ∑ i ∈ range n, x (i + 1) ^ 2) ∧
    2006 ∣ x 2006

private lemma coprime_aux {p : ℕ} (hp : p.Prime)
    (no : ∀ i : Fin p, ¬ p ∣ i.val * (i.val + 1) + 1) (a : ℕ) :
    p.Coprime (a * (a + 1) + 1) := by
  apply hp.coprime_iff_not_dvd.mpr
  have h : a % p ≡ a [MOD p] := Nat.mod_mod _ _
  exact fun d ↦ no ⟨_, Nat.mod_lt a hp.pos⟩
    ((((h.mul (h.add_right 1)).add_right 1).dvd_iff (dvd_refl p)).mpr d)

private lemma coprime (a : ℕ) : Nat.Coprime 2006 (a * (a + 1) + 1) := by
  rw [show 2006 = 2 * 17 * 59 by decide, Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_left]
  exact ⟨⟨coprime_aux (by decide) (by decide +kernel) a,
    coprime_aux (by decide) (by decide +kernel) a⟩,
    coprime_aux (by decide) (by decide +kernel) a⟩

private def term (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => a
  | 2 => a ^ 2
  | n + 3 => term a (n + 2) * (term a (n + 2) + 1)

private lemma sums (a n : ℕ) : term a (n + 2) = ∑ i ∈ range (n + 1), term a (i + 1) ^ 2 := by
  induction n with
  | zero => simp [term]
  | succ n ih =>
    rw [sum_range_succ, ← ih, term]
    ring

private lemma back (x : ℕ → ℕ) (step : ∀ n, x (n + 3) = x (n + 2) * (x (n + 2) + 1))
    (k : ℕ) : 2006 ∣ x (k + 3) ↔ 2006 ∣ x 3 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [step (k + 1), ← ih]
    have c : Nat.Coprime 2006 (x (k + 3) + 1) := by rw [step]; exact coprime _
    exact ⟨c.dvd_of_dvd_mul_right, fun h ↦ dvd_mul_of_dvd_left h _⟩

public theorem solution : IsLeast {a : ℕ | 0 < a ∧ Works a} 472 := by
  constructor
  · refine ⟨by decide, term 472, rfl, ?_, ?_⟩
    · rintro (_ | n) hn
      · omega
      · exact sums _ _
    · exact (back (term 472) (fun _ ↦ rfl) 2003).mpr (by decide)
  · rintro a ⟨ha, x, h, rule, d⟩
    have sums' (n : ℕ) := rule (n + 1) (Nat.succ_pos _)
    have step (n : ℕ) : x (n + 3) = x (n + 2) * (x (n + 2) + 1) := by
      rw [sums' (n + 1), sum_range_succ, ← sums' n]
      ring
    have h₂ : x 2 = a ^ 2 := by simpa [h] using sums' 0
    have h₃ := (back x step 2003).mp d
    rw [step 0, h₂] at h₃
    have check : ∀ i : Fin 472, 0 < i.val → ¬ 2006 ∣ i.val ^ 2 * (i.val ^ 2 + 1) := by
      decide +kernel
    by_contra! bad
    exact check ⟨a, bad⟩ ha h₃

end Bariz.Turkey.TST2006.P4
