module

public import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

/-!
# Turkey JBMO Team Selection Test 2015, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1261876p6553994)

## Restatement

Call a real number quadratic if it is a root of $ax^2+bx+c=0$ for some
integers $a,b,c$ with $1\le |a|,|b|,|c|\le10$. Find the smallest positive
integer $n$ for which at least one of the intervals
$$
\left(n-\frac13,n\right),\qquad\left(n,n+\frac13\right)
$$
contains no quadratic number.

## Solution

**Answer.** $11$.

If $x\ge11$ is a quadratic number, then
$$
x^2\le |ax^2|=|bx+c|\le10x+10,
$$
which is impossible since $x(x-10)\ge11$. So the second interval is
empty of quadratic numbers for $n=11$.

For $4\le n\le10$, consider $x^2-nx+1$ and $x^2-nx-1$.
The first changes sign on the first interval and the second on the second,
since $(n-1/3)/3>1$. For the three smaller values of $n$, the following
pairs of polynomials have the same property.
$$
\begin{array}{c|cc}
n & \text{left interval} & \text{right interval}\\ \hline
1 & x^2+3x-3 & x^2+3x-5\\
2 & x^2+2x-7 & x^2+2x-9\\
3 & x^2-x-5 & x^2-3x-1
\end{array}
$$
By continuity, each indicated interval contains a root. $\square$
-/

namespace Bariz.Turkey.JTST2015.P5

public abbrev Allowed (a : ℤ) : Prop := 1 ≤ |a| ∧ |a| ≤ 10

@[expose] public def Quadratic (x : ℝ) : Prop :=
  ∃ a b c : ℤ, Allowed a ∧ Allowed b ∧ Allowed c ∧ a * x ^ 2 + b * x + c = 0

@[expose] public def HasRoot (l r : ℝ) : Prop := ∃ x, l < x ∧ x < r ∧ Quadratic x

@[expose] public def Missing (n : ℕ) : Prop :=
  ¬HasRoot (n - 1/3) n ∨ ¬HasRoot n (n + 1/3)

private lemma below {x : ℝ} (h : Quadratic x) : x < 11 := by
  obtain ⟨a, b, c, ha, hb, hc, eq⟩ := h
  by_contra! hx
  have ha' : (1 : ℝ) ≤ |(a : ℝ)| := by exact_mod_cast ha.1
  have hb' : |(b : ℝ)| ≤ 10 := by exact_mod_cast hb.2
  have hc' : |(c : ℝ)| ≤ 10 := by exact_mod_cast hc.2
  have pos : 0 ≤ x := by linarith
  have bound : x ^ 2 ≤ 10 * x + 10 := calc
    _ ≤ |(a : ℝ)| * x ^ 2 := le_mul_of_one_le_left (sq_nonneg x) ha'
    _ = |(a : ℝ) * x ^ 2| := by rw [abs_mul, abs_of_nonneg (sq_nonneg x)]
    _ = |(b : ℝ) * x + c| := by
      rw [show (a : ℝ) * x ^ 2 = -(b * x + c) by linarith, abs_neg]
    _ ≤ |(b : ℝ) * x| + |(c : ℝ)| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul, abs_of_nonneg pos]
      exact add_le_add (mul_le_mul_of_nonneg_right hb' pos) hc'
  nlinarith

private lemma crossing {l r : ℝ} (b c : ℤ) (hb : Allowed b) (hc : Allowed c)
    (lt : l ≤ r) (left : l ^ 2 + b * l + c < 0) (right : 0 < r ^ 2 + b * r + c) :
    HasRoot l r := by
  let f := fun x : ℝ => x ^ 2 + b * x + c
  have cont : Continuous f := by unfold f; continuity
  obtain ⟨x, ⟨hx, hy⟩, h⟩ := intermediate_value_Ioo lt cont.continuousOn
    (show (0 : ℝ) ∈ Set.Ioo (f l) (f r) from ⟨left, right⟩)
  exact ⟨x, hx, hy, 1, b, c, by decide, hb, hc, by simpa [f] using h⟩

private lemma both (n : ℕ) (hn : 0 < n) (hi : n ≤ 10) :
    HasRoot (n - 1/3) n ∧ HasRoot n (n + 1/3) := by
  by_cases small : n ≤ 3
  · interval_cases n
    · exact ⟨crossing 3 (-3) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num),
        crossing 3 (-5) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)⟩
    · exact ⟨crossing 2 (-7) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num),
        crossing 2 (-9) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)⟩
    · exact ⟨crossing (-1) (-5) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num),
        crossing (-3) (-1) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)⟩
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast (show 4 ≤ n by omega)
  have ok : Allowed (-(n : ℤ)) := by simp [Allowed]; omega
  constructor
  · apply crossing (-(n : ℤ)) 1 ok (by decide) <;> push_cast <;> linarith
  · apply crossing (-(n : ℤ)) (-1) ok (by decide) <;> push_cast <;> linarith

public theorem solution : Missing 11 ∧ ∀ n, 0 < n → Missing n → 11 ≤ n := by
  constructor
  · right
    rintro ⟨x, h, _, hx⟩
    exact (below hx).not_ge (by simpa using h.le)
  · intro n hn h
    by_contra! hi
    obtain ⟨l, r⟩ := both n hn (by omega)
    exact h.elim (· l) (· r)

end Bariz.Turkey.JTST2015.P5
