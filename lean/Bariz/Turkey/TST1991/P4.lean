module

public import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Turkey Team Selection Test 1991, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h396478p2204788)

## Restatement

A frog starts on the leftmost of $N\ge1$ stones in a row. At each jump,
independently of its earlier jumps, it moves one place to the left with
probability $p$ and one place to the right with probability $1-p$.
Jumping beyond either end lands the frog in the water. Prove that if
$p<1/3$, the probability of falling into the water to the right exceeds
$1/2$.

## Solution

Number the stones from $1$ to $N$ and the two exits $0$ and $N+1$.
Write $P_k(t)$ for the probability of reaching the right exit in at most
$t$ jumps from $k$. Conditioning on the first jump gives
$$
P_k(t+1)=pP_{k-1}(t)+(1-p)P_{k+1}(t)\qquad(1\le k\le N).
$$
As $t$ increases, the events are nested. Their probabilities thus
increase to the probability $P_k$ of ever reaching the right exit.
Taking limits and rearranging gives
$$
(1-p)P_{k+1}-pP_k=(1-p)P_k-pP_{k-1}.
$$
This quantity is constant, so using $P_0=0$ and $P_{N+1}=1$ we get
$$
(1-p)P_1=1-p-pP_N\ge1-2p>\frac{1-p}{2}.
$$
Dividing by $1-p>0$ proves the claim. $\square$
-/

namespace Bariz.Turkey.TST1991.P4

open Filter
open scoped Topology

/-- Probability of reaching the right exit in at most t jumps starting from k. -/
@[expose] public noncomputable def byTime (N : ℕ) (p : ℝ) : ℕ → ℕ → ℝ
  | 0, k => if N < k then 1 else 0
  | _ + 1, 0 => 0
  | t + 1, k + 1 =>
    if N < k + 1 then 1 else p * byTime N p t k + (1 - p) * byTime N p t (k + 2)

private lemma increasing (N : ℕ) {p : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ 1 - p) (k : ℕ) :
    Monotone (fun t => byTime N p t k) := by
  apply monotone_nat_of_le_succ
  intro t
  induction t generalizing k with
  | zero =>
    cases k with
    | zero => simp [byTime]
    | succ k =>
      simp only [byTime]
      split_ifs <;> first | exact le_rfl | positivity
  | succ t ih =>
    cases k with
    | zero => simp [byTime]
    | succ k =>
      rw [byTime, byTime]
      split
      · exact le_rfl
      · exact add_le_add (mul_le_mul_of_nonneg_left (ih k) hp)
          (mul_le_mul_of_nonneg_left (ih (k + 2)) hq)

private lemma bounded (N : ℕ) {p : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ 1 - p) (t k : ℕ) :
    byTime N p t k ≤ 1 := by
  induction t generalizing k with
  | zero => simp only [byTime]; split <;> simp
  | succ t ih =>
    cases k with
    | zero => simp [byTime]
    | succ k =>
      rw [byTime]
      split
      · exact le_rfl
      · linarith only [mul_le_mul_of_nonneg_left (ih k) hp,
          mul_le_mul_of_nonneg_left (ih (k + 2)) hq]

public theorem solution (N : ℕ) (_hN : 0 < N) (p : ℝ) (hp : 0 ≤ p) (small : p < 1 / 3) :
    ∃ P : ℝ, 1 / 2 < P ∧ Tendsto (fun t => byTime N p t 1) atTop (𝓝 P) := by
  have hq : 0 ≤ 1 - p := by linarith
  let P (k : ℕ) := ⨆ t, byTime N p t k
  have lim (k : ℕ) : Tendsto (fun t => byTime N p t k) atTop (𝓝 (P k)) :=
    tendsto_atTop_ciSup (increasing N hp hq k)
      ⟨1, by rintro _ ⟨t, rfl⟩; exact bounded N hp hq t k⟩
  have left : P 0 = 0 :=
    tendsto_nhds_unique (lim 0) (tendsto_const_nhds.congr fun t => by cases t <;> simp [byTime])
  have right : P (N + 1) = 1 :=
    tendsto_nhds_unique (lim (N + 1))
      (tendsto_const_nhds.congr fun t => by cases t <;> simp [byTime])
  have recStep (k : ℕ) (hk : k < N) : P (k + 1) = p * P k + (1 - p) * P (k + 2) := by
    apply tendsto_nhds_unique ((lim (k + 1)).comp (tendsto_add_atTop_nat 1))
    refine ((lim k).const_mul p |>.add ((lim (k + 2)).const_mul (1 - p))).congr fun t => ?_
    simp [Function.comp, byTime, not_le.mpr hk]
  have invariant (k : ℕ) (hk : k ≤ N) :
      (1 - p) * P (k + 1) - p * P k = (1 - p) * P 1 := by
    induction k with
    | zero => simp [left]
    | succ k ih => linarith only [ih (by omega), recStep k hk]
  have bound : P N ≤ 1 := ciSup_le fun t => bounded N hp hq t N
  have eq := invariant N le_rfl
  rw [right] at eq
  refine ⟨P 1, ?_, lim 1⟩
  apply lt_of_mul_lt_mul_left _ hq
  linarith only [eq, small, mul_le_mul_of_nonneg_left bound hp]

end Bariz.Turkey.TST1991.P4
