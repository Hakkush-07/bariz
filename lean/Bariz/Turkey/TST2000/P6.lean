module

public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Turkey Team Selection Test 2000, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h396244p2203321)

## Restatement

Let $f:\mathbb R\to\mathbb R$ satisfy
$$|f(x+y)-f(x)-f(y)|\le1$$
for all real $x,y$. Prove that there is an additive function
$g:\mathbb R\to\mathbb R$ with $|f(x)-g(x)|\le1$ for every real $x$.

## Solution

Induction gives $|f(nx)-nf(x)|\le n-1$ for each positive integer $n$.
Apply this bound to $f(mnx)$ in two ways to obtain
$$
m(f(nx)-1)\le f(mnx)\le n(f(mx)+1).
$$
Therefore $g(x)=\sup_{n\ge1}(f(nx)-1)/n$ is well defined and
$$f(nx)-1\le ng(x)\le f(nx)+1$$
for every positive integer $n$. In particular $|f(x)-g(x)|\le1$.
Applying these bounds at $x+y,x,y$ and the original inequality at
$nx,ny$ gives $n|g(x+y)-g(x)-g(y)|\le4$. Since $n$ can be arbitrarily
large, $g$ is additive. $\square$
-/

namespace Bariz.Turkey.TST2000.P6

private lemma scale {f : ℝ → ℝ} (h : ∀ x y, |f (x + y) - f x - f y| ≤ 1)
    (x : ℝ) (n : ℕ) (hn : 0 < n) :
    n * (f x - 1) ≤ f (n * x) ∧ f (n * x) ≤ n * (f x + 1) := by
  suffices n * (f x - 1) + 1 ≤ f (n * x) ∧ f (n * x) ≤ n * (f x + 1) - 1 by
    constructor <;> linarith
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n _ ih =>
    rw [Nat.cast_succ, add_mul _ _ x, one_mul]
    have step := abs_le.mp (h (n * x) x)
    constructor <;> linarith

private lemma sandwich {f : ℝ → ℝ} (h : ∀ x y, |f (x + y) - f x - f y| ≤ 1)
    (x : ℝ) : ∃ t : ℝ, ∀ n : ℕ, 0 < n →
      f (n * x) - 1 ≤ n * t ∧ n * t ≤ f (n * x) + 1 := by
  let S := {u : ℝ | ∃ n : ℕ, 0 < n ∧ (f (n * x) - 1) / n = u}
  have ub (m : ℕ) (hm : 0 < m) : ∀ u ∈ S, u ≤ (f (m * x) + 1) / m := by
    rintro _ ⟨n, hn, rfl⟩
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have lo := (scale h (n * x) m hm).1
    rw [mul_left_comm] at lo
    linarith only [lo, (scale h (m * x) n hn).2]
  refine ⟨sSup S, fun n hn => ?_⟩
  have hn' : 0 < (n : ℝ) := by positivity
  have mem : (f (n * x) - 1) / n ∈ S := ⟨n, hn, rfl⟩
  rw [mul_comm (n : ℝ) (sSup S)]
  exact ⟨(div_le_iff₀ hn').mp (le_csSup ⟨_, ub n hn⟩ mem),
    (le_div_iff₀ hn').mp (csSup_le ⟨_, mem⟩ (ub n hn))⟩

public theorem solution (f : ℝ → ℝ) (h : ∀ x y, |f (x + y) - f x - f y| ≤ 1) :
    ∃ g : ℝ → ℝ, (∀ x, |f x - g x| ≤ 1) ∧ ∀ x y, g (x + y) = g x + g y := by
  choose g hg using sandwich h
  refine ⟨g, fun x => ?_, fun x y => ?_⟩
  · have e := hg x 1 (by decide)
    rw [Nat.cast_one, one_mul, one_mul] at e
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · by_contra bad
    let d := g (x + y) - (g x + g y)
    have hd : 0 < |d| := abs_pos.mpr (sub_ne_zero.mpr bad)
    obtain ⟨n, hn⟩ := exists_nat_gt (4 / |d|)
    have pn : 0 < (n : ℝ) := lt_trans (by positivity) hn
    have pos : 0 < n := by exact_mod_cast pn
    have bound : |(n : ℝ) * d| ≤ 4 := by
      have s := hg (x + y) n pos
      rw [mul_add] at s
      unfold d
      apply abs_le.mpr
      constructor <;> linarith only [s, hg x n pos, hg y n pos,
        abs_le.mp (h (n * x) (n * y))]
    rw [abs_mul, abs_of_pos pn] at bound
    exact (not_lt_of_ge bound) ((div_lt_iff₀ hd).mp hn)

end Bariz.Turkey.TST2000.P6
