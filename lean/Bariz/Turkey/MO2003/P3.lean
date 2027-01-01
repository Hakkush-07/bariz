module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp

/-!
# Turkey Mathematical Olympiad 2003, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h260678p1418140)

## Restatement

Suppose $f:\mathbb R\to\mathbb R$ satisfies
$$
f(tx+(1-t)y)\le tf(x)+(1-t)f(y)
$$
for all real $x,y$ and $0<t<1$. If $a_1\ge a_2\ge\cdots\ge a_{2003}$
and $a_{2004}=a_1$, prove that
$$
\sum_{k=1}^{2003}f(a_{k+1})a_k\le
\sum_{k=1}^{2003}f(a_k)a_{k+1}.
$$

## Solution

Write $[x,y]=xf(y)-yf(x)$. For $x\ge y\ge z$ we have
$$
[x,y]+[y,z]\le[x,z].
$$
Indeed this says $(x-z)f(y)\le(y-z)f(x)+(x-y)f(z)$, which is
convexity at $y$ when $x>y>z$, and an equality otherwise.

Applying this repeatedly, we obtain
$$
[a_1,a_2]+[a_2,a_3]+\cdots+[a_{2002},a_{2003}]
\le[a_1,a_{2003}].
$$
Adding $[a_{2003},a_1]$ finishes the proof. $\square$
-/

namespace Bariz.Turkey.MO2003.P3

open Finset

@[expose] public def Convex (f : ℝ → ℝ) :=
  ∀ x y t : ℝ, 0 < t → t < 1 → f (t * x + (1 - t) * y) ≤ t * f x + (1 - t) * f y

private noncomputable def edge (f : ℝ → ℝ) (x y : ℝ) := x * f y - y * f x

variable {f : ℝ → ℝ} {a : ℕ → ℝ}

private lemma triangle (hf : Convex f) {x y z : ℝ} (h₁ : y ≤ x) (h₂ : z ≤ y) :
    edge f x y + edge f y z ≤ edge f x z := by
  rcases h₁.eq_or_lt with rfl | hy
  · simp [edge]
  rcases h₂.eq_or_lt with rfl | hz
  · simp [edge]
  have d : 0 < x - z := sub_pos.mpr (hz.trans hy)
  let t := (y - z) / (x - z)
  have he : y = t * x + (1 - t) * z := by
    unfold t
    field_simp
    ring
  have h := hf x z t (div_pos (sub_pos.mpr hz) d) ((div_lt_one d).mpr (by linarith))
  rw [← he] at h
  unfold t at h
  field_simp at h
  unfold edge
  linarith

private lemma chain (hf : Convex f) (n : ℕ) (h : ∀ i < n, a (i + 1) ≤ a i) :
    a n ≤ a 0 ∧ (∑ i ∈ range n, edge f (a i) (a (i + 1))) ≤ edge f (a 0) (a n) := by
  induction n with
  | zero => simp [edge]
  | succ n ih =>
    obtain ⟨hn, hs⟩ := ih (fun i hi => h i (by omega))
    have last := h n (by omega)
    rw [sum_range_succ]
    exact ⟨last.trans hn, (add_le_add_left hs _).trans (triangle hf hn last)⟩

public theorem cyclic (hf : Convex f) {n : ℕ} (h : ∀ i < n, a (i + 1) ≤ a i)
    (close : a (n + 1) = a 0) :
    (∑ i ∈ range (n + 1), f (a (i + 1)) * a i) ≤
      ∑ i ∈ range (n + 1), f (a i) * a (i + 1) := by
  rw [← sub_nonpos, ← sum_sub_distrib]
  simp_rw [mul_comm (f _) _]
  change (∑ i ∈ range (n + 1), edge f (a i) (a (i + 1))) ≤ 0
  rw [sum_range_succ, close]
  have bound := (chain hf n h).2
  have cancel : edge f (a n) (a 0) = -edge f (a 0) (a n) := by unfold edge; ring
  rw [cancel]
  exact sub_nonpos.mpr bound

public theorem solution (hf : Convex f) (h : ∀ i < 2002, a (i + 1) ≤ a i)
    (close : a 2003 = a 0) :
    (∑ i ∈ range 2003, f (a (i + 1)) * a i) ≤
      ∑ i ∈ range 2003, f (a i) * a (i + 1) :=
  cyclic hf h close

end Bariz.Turkey.MO2003.P3
