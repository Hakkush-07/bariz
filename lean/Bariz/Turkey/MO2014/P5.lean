module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Turkey Mathematical Olympiad 2014, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h614341p3655539)

## Restatement

Find all positive integers $n$ for which there exist pairwise distinct nonzero
real numbers $a_1,\ldots,a_n$ satisfying
$$
\left\{a_i+\frac{(-1)^i}{a_i}:1\le i\le n\right\}
=\{a_i:1\le i\le n\}.
$$

## Solution

**Answer.** All odd integers $n\ge3$.

Both sets have $n$ elements. Equating the sums of their squares, we obtain
$$
2\sum_{i=1}^n(-1)^i+\sum_{i=1}^n\frac1{a_i^2}=0.
$$
Thus $n$ is odd, and $n=1$ is clearly impossible.

Let $n=2k+1$ with $k\ge1$. Put $f(x)=x+1/x$ and $g(x)=x-1/x$. Starting
from $u_0=t>0$, define
$$
u_{j+1}=g(f(u_j))=u_j+\frac1{u_j(u_j^2+1)}.
$$
We claim that $t$ can be chosen so that $g(u_k)=t$, or equivalently
$u_k(u_k-t)=1$.

Indeed, the $u_j$ increase strictly with $j$ and depend continuously on $t$.
At $t=1/2$ we have $u_k\ge u_1=21/10$, so $u_k(u_k-t)>1$.
At $t=2k+1$ every increment is at most $1/t^2$. Hence
$u_k-t\le k/t^2$ and $u_k\le2t$, so
$$
u_k(u_k-t)\le \frac{2k}{t}<1.
$$
The claim follows by continuity.

Now take the list
$$
u_k,\ u_0,\ f(u_0),\ u_1,\ f(u_1),\ \ldots,\ u_{k-1},\ f(u_{k-1}).
$$
The required operation sends each entry to the next, with the last sent
to the first. Finally, $g$ is strictly increasing on the positive reals and
$$
g(u_k)=u_0<u_1<\cdots<u_k,\qquad g(f(u_j))=u_{j+1}.
$$
Thus the values $f(u_j)$ are distinct and all exceed $u_k$. This proves
that all $2k+1$ entries are distinct. $\square$

## Formalization

Entry $a_{i+1}$ is stored at index $i$, starting at zero.
-/

namespace Bariz.Turkey.MO2014.P5

open Finset

@[expose] public noncomputable def changeAt (a : ℕ → ℝ) (i : ℕ) :=
  a i + (-1 : ℝ) ^ (i + 1) / a i

@[expose] public def Possible (n : ℕ) : Prop :=
  ∃ a : ℕ → ℝ, (∀ i < n, a i ≠ 0) ∧ Set.InjOn a ↑(range n) ∧
    (range n).image (changeAt a) = (range n).image a

private lemma alternate (k : ℕ) :
    ∑ i ∈ range (2 * k), 2 * (-1 : ℝ) ^ (i + 1) = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, pow_succ _ (2 * k + 1)]
    ring

private lemma necessary {n : ℕ} (hn : 0 < n) (p : Possible n) : Odd n ∧ 3 ≤ n := by
  obtain ⟨a, nz, inj, eq⟩ := p
  have ne : n ≠ 1 := by
    rintro rfl
    have e : a 0 + -1 / a 0 = a 0 := by simpa [changeAt] using eq
    exact (div_ne_zero (by norm_num : (-1 : ℝ) ≠ 0) (nz 0 hn)) (by linarith)
  have odd : Odd n := by
    rcases Nat.even_or_odd n with h | h
    · obtain ⟨k, hk⟩ := h
      have inj' : Set.InjOn (changeAt a) ↑(range n) :=
        card_image_iff.mp (by rw [eq, card_image_iff.mpr inj])
      have total := congrArg (fun s : Finset ℝ => ∑ x ∈ s, x ^ 2) eq
      rw [sum_image inj', sum_image inj] at total
      have gap (i : ℕ) (hi : i ∈ range n) :
          a i ^ 2 + 2 * (-1 : ℝ) ^ (i + 1) < changeAt a i ^ 2 := by
        have h := nz i (mem_range.mp hi)
        have e := sq_pos_of_ne_zero (div_ne_zero
          (pow_ne_zero (i + 1) (by norm_num : (-1 : ℝ) ≠ 0)) h)
        have t := div_mul_cancel₀ ((-1 : ℝ) ^ (i + 1)) h
        unfold changeAt
        linarith
      have le := sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hn.ne') gap
      rw [sum_add_distrib, total, show n = 2 * k by omega, alternate, add_zero] at le
      exact (lt_irrefl _ le).elim
    · exact h
  exact ⟨odd, by rw [Nat.odd_iff] at odd; omega⟩

private noncomputable def up (x : ℝ) := x + 1 / x
private noncomputable def down (x : ℝ) := x - 1 / x

private noncomputable def u (t : ℝ) : ℕ → ℝ
  | 0 => t
  | j + 1 => u t j + 1 / (u t j * (u t j ^ 2 + 1))

variable {t : ℝ}

private lemma pos (ht : 0 < t) (j : ℕ) : 0 < u t j := by
  induction j with
  | zero => exact ht
  | succ j h =>
    rw [u]
    positivity

private lemma increasing (ht : 0 < t) : StrictMono (u t) := by
  apply strictMono_nat_of_lt_succ
  intro j
  have := pos ht j
  rw [u]
  exact lt_add_of_pos_right _ (by positivity)

private lemma iteration (ht : 0 < t) (j : ℕ) : down (up (u t j)) = u t (j + 1) := by
  have := pos ht j
  rw [u]
  unfold down up
  field_simp
  ring

private lemma estimate (ht : 1 ≤ t) (j : ℕ) : (u t j - t) * t ^ 2 ≤ j := by
  have ht' : 0 < t := by linarith
  induction j with
  | zero => simp [u]
  | succ j ih =>
    have lo : t ≤ u t j := (increasing ht').monotone (Nat.zero_le j)
    have big : t ^ 2 ≤ u t j * (u t j ^ 2 + 1) := by
      apply (pow_le_pow_left₀ ht'.le lo 2).trans
      nlinarith [mul_nonneg (sub_nonneg.mpr (ht.trans lo)) (sq_nonneg (u t j))]
    have den : 0 < u t j * (u t j ^ 2 + 1) := lt_of_lt_of_le (by positivity) big
    have le := mul_le_mul_of_nonneg_left big (one_div_pos.mpr den).le
    rw [one_div_mul_cancel den.ne'] at le
    rw [u, Nat.cast_succ]
    linarith

private lemma continuous_u {s : Set ℝ} (h : ∀ t ∈ s, 0 < t) (j : ℕ) :
    ContinuousOn (fun t => u t j) s := by
  induction j with
  | zero => exact continuousOn_id
  | succ j ih =>
    simp only [u]
    exact ih.add (continuousOn_const.div (ih.mul ((ih.pow 2).add continuousOn_const))
      fun t ht => mul_ne_zero (pos (h t ht) j).ne' (by dsimp; positivity))

private lemma end_bound (k : ℕ) (e : t = 2 * k + 1) : u t k * (u t k - t) < 1 := by
  have h : 1 ≤ t := by rw [e]; simp
  have ht : 0 < t := by linarith
  have hx : 0 ≤ u t k - t := sub_nonneg.mpr ((increasing ht).monotone (Nat.zero_le k))
  have x := estimate h k
  have ub : u t k ≤ 2 * t := by
    nlinarith only [x, h, e, mul_nonneg hx (show 0 ≤ t ^ 2 - 1 by nlinarith)]
  apply lt_of_mul_lt_mul_right _ (sq_pos_of_pos ht).le
  linarith only [mul_le_mul_of_nonneg_left x (pos ht k).le,
    mul_le_mul_of_nonneg_right ub (Nat.cast_nonneg (α := ℝ) k), e,
    mul_pos ht (show 0 < t - 2 * k by linarith)]

private lemma root (k : ℕ) (hk : 1 ≤ k) : ∃ t, 0 < t ∧ down (u t k) = t := by
  let b := 2 * (k : ℝ) + 1
  have low : 1 / 2 ≤ b := by unfold b; linarith [Nat.cast_nonneg (α := ℝ) k]
  have large : 1 ≤ u (1 / 2) k * (u (1 / 2) k - 1 / 2) := by
    have le := (increasing (show (0 : ℝ) < 1 / 2 by norm_num)).monotone hk
    norm_num [u] at le
    nlinarith
  have c := continuous_u (s := Set.Icc (1 / 2) b) (fun _ h => by linarith [h.1]) k
  obtain ⟨t, ht, eq⟩ := intermediate_value_Icc' low
    (f := fun t => u t k * (u t k - t)) (c.mul (c.sub continuousOn_id))
    (show 1 ∈ Set.Icc _ _ from ⟨(end_bound k rfl).le, large⟩)
  have h : 0 < t := by linarith [ht.1]
  refine ⟨t, h, ?_⟩
  unfold down
  have := pos h k
  field_simp
  linarith

private lemma above {k : ℕ} (ht : 0 < t) (rooted : down (u t k) = t) (j : ℕ) :
    u t k < up (u t j) := by
  have hj := pos ht j
  have h : 0 < up (u t j) := by unfold up; positivity
  by_contra! le
  have d : down (up (u t j)) ≤ down (u t k) :=
    sub_le_sub le (one_div_le_one_div_of_le h le)
  rw [iteration ht, rooted] at d
  exact (increasing ht (Nat.zero_lt_succ j)).not_ge d

private noncomputable def term (t : ℝ) (k i : ℕ) : ℝ :=
  if i = 0 then u t k else if i % 2 = 1 then u t (i / 2) else up (u t (i / 2 - 1))

private lemma distinct {k : ℕ} (ht : 0 < t) (r : down (u t k) = t) :
    Set.InjOn (term t k) ↑(range (2 * k + 1)) := by
  let h := (increasing ht).injective
  have high {i j : ℕ} (eq : up (u t i) = up (u t j)) : i = j := by
    have e := congrArg down eq
    rw [iteration ht, iteration ht] at e
    exact Nat.succ.inj (h e)
  have sep (i j : ℕ) (ij : i ≤ k) : u t i ≠ up (u t j) :=
    ((increasing ht).monotone ij |>.trans_lt (above ht r j)).ne
  intro i hi j hj eq
  rw [mem_coe, mem_range] at hi hj
  unfold term at eq
  split_ifs at eq
  · omega
  · have := h eq; omega
  · exact (sep _ _ le_rfl eq).elim
  · have := h eq; omega
  · have := h eq; omega
  · exact (sep _ _ (by omega) eq).elim
  · exact (sep _ _ le_rfl eq.symm).elim
  · exact (sep _ _ (by omega) eq.symm).elim
  · have := high eq; omega

private lemma transition {k : ℕ} (hk : 1 ≤ k) (ht : 0 < t) (r : down (u t k) = t)
    (i : ℕ) (hi : i < 2 * k + 1) :
    changeAt (term t k) i = term t k (if i = 2 * k then 0 else i + 1) := by
  by_cases z : i = 0
  · subst i
    rw [ite_eq_right (by omega : 0 ≠ 2 * k)]
    simpa [changeAt, term, u, sub_eq_add_neg, down, neg_div] using r
  unfold changeAt
  rcases Nat.even_or_odd (i + 1) with e | e
  · rw [e.neg_one_pow]
    rw [Nat.even_iff] at e
    rw [ite_eq_right (by omega : i ≠ 2 * k)]
    simp only [term, ite_eq_right z, ite_eq_left (by omega : i % 2 = 1), Nat.succ_ne_zero,
      ↓reduceIte,
      ite_eq_right (by omega : (i + 1) % 2 ≠ 1), show (i + 1) / 2 - 1 = i / 2 by omega]
    rfl
  · rw [e.neg_one_pow, neg_div, ← sub_eq_add_neg]
    rw [Nat.odd_iff] at e
    rw [term, ite_eq_right z, ite_eq_right (by omega : i % 2 ≠ 1)]
    change down (up (u t _)) = _
    rw [iteration ht, show i / 2 - 1 + 1 = i / 2 by omega]
    by_cases last : i = 2 * k
    · rw [ite_eq_left last, term, ite_eq_left rfl, show i / 2 = k by omega]
    · rw [ite_eq_right last, term, ite_eq_right (Nat.succ_ne_zero _), ite_eq_left e,
        show (i + 1) / 2 = i / 2 by omega]

private lemma construction (k : ℕ) (hk : 1 ≤ k) : Possible (2 * k + 1) := by
  obtain ⟨t, ht, r⟩ := root k hk
  refine ⟨term t k, ?_, distinct ht r, ?_⟩
  · intro i _
    have h (j : ℕ) : up (u t j) ≠ 0 := by
      have := pos ht j
      unfold up
      positivity
    unfold term
    split_ifs
    · exact (pos ht _).ne'
    · exact (pos ht _).ne'
    · exact h _
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    rw [mem_range] at hi
    exact mem_image.mpr ⟨_, mem_range.mpr (by split <;> omega), (transition hk ht r i hi).symm⟩
  · intro hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    rw [mem_range] at hi
    cases i with
    | zero =>
      refine mem_image.mpr ⟨2 * k, mem_range.mpr (by omega), ?_⟩
      rw [transition hk ht r _ (by omega), ite_eq_left rfl]
    | succ i =>
      refine mem_image.mpr ⟨i, mem_range.mpr (by omega), ?_⟩
      rw [transition hk ht r _ (by omega), ite_eq_right (by omega : i ≠ 2 * k)]

public theorem solution (n : ℕ) (hn : 0 < n) : Possible n ↔ Odd n ∧ 3 ≤ n := by
  refine ⟨necessary hn, ?_⟩
  rintro ⟨⟨k, rfl⟩, le⟩
  exact construction k (by omega)

end Bariz.Turkey.MO2014.P5
