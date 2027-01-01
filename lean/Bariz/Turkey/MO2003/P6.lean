module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
public import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin

/-!
# Turkey Mathematical Olympiad 2003, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h260682p1418156)

## Restatement

A board with $m$ rows and $n$ columns is filled with zeros and ones. The
filling is fair if there are equally many zeros and ones. A real number $a$
is called beautiful if there are positive integers $m,n$ and a fair filling
such that in every row and every column the percentage of ones is either
at least $a$ or at most $100-a$. Find the largest beautiful number.

## Solution

The answer is $75$, attained by
$$
\begin{pmatrix}
1&1&1&0\\
0&1&0&0\\
0&1&1&1\\
0&0&1&0
\end{pmatrix}.
$$

Suppose $a>75$ is beautiful. Replace each zero by $-1$, and write $x_{ij}$
for the resulting entries. Let $u_i$ and $v_j$ be the row and column sums,
$r_i$ and $c_j$ their signs, and $R=\sum_i r_i$, $C=\sum_j c_j$.

Each $|u_i|$ exceeds $n/2$. Since the row sums add up to zero, their
positive and negative parts have the same total. There are $(m+R)/2$
positive and $(m-R)/2$ negative rows, so
$$
2\sum_i r_i u_i>n(m+|R|).
$$
Similarly $2\sum_j c_j v_j>m(n+|C|)$. On the other hand,
$(r_i+c_j)x_{ij}\le1+r_ic_j$, so
$$
\sum_i r_i u_i+\sum_j c_j v_j\le mn+RC.
$$
Together these give $n|R|+m|C|<2RC$, which is impossible since
$|R|\le m$ and $|C|\le n$. $\square$

## Formalization

We use $-1$ and $1$ as above. On a line of length $n$ and sum $u$,
the two alternatives are equivalent to $(2a-100)n\le100|u|$.
-/

namespace Bariz.Turkey.MO2003.P6

open Finset

@[expose] public def Beautiful (a : ℝ) :=
  ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ ∃ x : Fin m → Fin n → ℝ,
    (∀ i j, x i j = 1 ∨ x i j = -1) ∧ (∑ i, ∑ j, x i j) = 0 ∧
    (∀ i, (2 * a - 100) * n ≤ 100 * |∑ j, x i j|) ∧
    (∀ j, (2 * a - 100) * m ≤ 100 * |∑ i, x i j|)

private lemma signs {m : ℕ} (hm : 0 < m) (n : ℝ) (hn : 0 < n)
    (u : Fin m → ℝ) (hz : ∑ i, u i = 0) (h : ∀ i, n < 2 * |u i|) :
    ∃ r : Fin m → ℝ, (∀ i, r i = 1 ∨ r i = -1) ∧ |∑ i, r i| ≤ m ∧
      n * (m + |∑ i, r i|) < 2 * ∑ i, r i * u i := by
  let r (i) : ℝ := if 0 ≤ u i then 1 else -1
  have unit (i) : r i = 1 ∨ r i = -1 := by unfold r; split <;> simp
  have large (i) : n < 2 * (r i * u i) := by
    unfold r
    split
    · next hi => simpa [abs_of_nonneg hi] using h i
    · next hi => simpa [abs_of_neg (lt_of_not_ge hi)] using h i
  have card : (∑ _i : Fin m, (1 : ℝ)) = m := by simp
  refine ⟨r, unit, ?_, ?_⟩
  · have ub : (∑ i, r i) ≤ m := by
      rw [← card]
      exact sum_le_sum fun i _ => by rcases unit i with eq | eq <;> linarith
    have lb : (∑ i, -r i) ≤ m := by
      rw [← card]
      exact sum_le_sum fun i _ => by rcases unit i with eq | eq <;> linarith
    rw [sum_neg_distrib] at lb
    exact abs_le.mpr ⟨by linarith, ub⟩
  have bound (e : ℝ) (he : e = 1 ∨ e = -1) :
      n * (m + e * ∑ i, r i) < 2 * ∑ i, r i * u i := by
    have some_sign : ∃ i, r i = e := by
      by_contra! hall
      have neg (i) : e * u i < 0 := by
        have hl := large i
        have ne := hall i
        rcases unit i with hi | hi <;> rcases he with rfl | rfl <;>
          first | contradiction | nlinarith
      have hh := sum_lt_sum_of_nonempty (s := univ) ⟨⟨0, hm⟩, mem_univ _⟩
        (fun i _ => neg i)
      rw [← mul_sum, hz] at hh
      simp at hh
    obtain ⟨k, hk⟩ := some_sign
    have sum : (∑ i, n * (1 + e * r i)) <
        ∑ i, (2 * (r i * u i) + 2 * e * u i) := by
      apply sum_lt_sum
      · intro i _
        have hl := large i
        rcases unit i with hi | hi <;> rw [hi] at hl ⊢ <;> rcases he with rfl | rfl <;> linarith
      · refine ⟨k, mem_univ _, ?_⟩
        have hl := large k
        rw [hk] at hl ⊢
        rcases he with rfl | rfl <;> linarith
    rw [← mul_sum, sum_add_distrib, card, ← mul_sum, sum_add_distrib,
      ← mul_sum, ← mul_sum, hz, mul_zero, add_zero] at sum
    exact sum
  rcases le_total 0 (∑ i, r i) with pos | neg
  · simpa [abs_of_nonneg pos] using bound 1 (Or.inl rfl)
  · simpa [abs_of_nonpos neg] using bound (-1) (Or.inr rfl)

private lemma upper {a : ℝ} (ha : Beautiful a) : a ≤ 75 := by
  by_contra! bad
  obtain ⟨m, n, hm, hn, x, cells, fair, rows, cols⟩ := ha
  have pm : (0 : ℝ) < m := by exact_mod_cast hm
  have pn : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨r, hr, br, sr⟩ := signs hm n pn (fun i => ∑ j, x i j) fair
    (fun i => by nlinarith [rows i])
  obtain ⟨c, hc, bc, sc⟩ := signs hn m pm (fun j => ∑ i, x i j) (by rw [sum_comm]; exact fair)
    (fun j => by nlinarith [cols j])
  have bound :
      (∑ i, r i * ∑ j, x i j) + (∑ j, c j * ∑ i, x i j) ≤
        (m : ℝ) * n + (∑ i, r i) * ∑ j, c j := by
    calc
      _ = ∑ i, ∑ j, (r i + c j) * x i j := by
        simp only [mul_sum, add_mul, sum_add_distrib]
        rw [sum_comm (f := fun j i => c j * x i j)]
      _ ≤ ∑ i, ∑ j, (1 + r i * c j) := by
        refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
        rcases hr i with h | h <;> rcases hc j with k | k <;>
          rcases cells i j with l | l <;> norm_num [h, k, l]
      _ = _ := by
        simp only [sum_add_distrib, ← mul_sum, ← sum_mul, sum_const, card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one]
  have est := mul_le_mul_of_nonneg_left bc (abs_nonneg (∑ i, r i))
  have est' := mul_le_mul_of_nonneg_right br (abs_nonneg (∑ j, c j))
  have prod := le_abs_self ((∑ i, r i) * ∑ j, c j)
  rw [abs_mul] at prod
  linarith only [sr, sc, bound, est, est', prod]

private noncomputable def board (i j : Fin 4) : ℝ :=
  if i = 0 then (if j = 3 then -1 else 1)
  else if i = 1 then (if j = 1 then 1 else -1)
  else if i = 2 then (if j = 0 then -1 else 1)
  else if j = 2 then 1 else -1

public theorem solution : IsGreatest {a : ℝ | Beautiful a} 75 := by
  refine ⟨⟨4, 4, by decide, by decide, board, ?_, ?_, ?_, ?_⟩, fun _ h => upper h⟩
  · intro i j
    unfold board
    split_ifs <;> simp
  · norm_num [Fin.sum_univ_four, board]
  · intro i
    fin_cases i <;> norm_num [Fin.sum_univ_four, board]
  · intro j
    fin_cases j <;> norm_num [Fin.sum_univ_four, board]

end Bariz.Turkey.MO2003.P6
