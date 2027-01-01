module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.BigOperators.Field

/-!
# Turkey Team Selection Test 2010, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h364706p2004376)

## Restatement

Let $\Lambda=\mathbb Z^2$. Call a function $f:\Lambda\to\{-1,1\}$ perfect
if for every $g:\Lambda\to\{-1,1\}$ differing from $f$ at only finitely
many points we have
$$
\sum_{0<d(P,Q)<2010}\frac{f(P)f(Q)-g(P)g(Q)}{d(P,Q)}\ge0,
$$
where $d(P,Q)$ is the Euclidean distance. Prove that there are infinitely
many perfect functions, no two of which are translates of each other.

## Solution

For each nonnegative integer $n$, put $f(x,y)=1$ when $y\ge nx$ and
$f(x,y)=-1$ otherwise. A translate shifts the threshold in every column
by the same amount, so its slope $n$ is unchanged.

Fix a displacement $v$ with $0<|v|<2010$. As $P$ moves to $P+v$, the
value of $f$ either never decreases or never increases, depending on the
sign of $v_y-nv_x$. Consider the first case and write $h=f-g$. For signs
$u,w$ we have $uw=1-|u-w|$. Hence
$$
f(P)f(P+v)-g(P)g(P+v)\ge h(P)-h(P+v).
$$
In the other case the same estimate holds with the right side negated.
Both right sides sum to zero over $P$ since $h$ has finite support.
Thus for each $v$ the contribution to the original sum is nonnegative.
$\square$

## Formalization

For each displacement $v$ it suffices to sum over $S\cup(S-v)$, where
$S$ contains the points of disagreement. All other terms vanish.
-/

namespace Bariz.Turkey.TST2010.P6

open Finset

public abbrev Point := ℤ × ℤ

@[expose] public def Signs (f : Point → ℝ) := ∀ p, f p = 1 ∨ f p = -1

@[expose] public noncomputable def length (v : Point) :=
  √((v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2)

open Classical in
@[expose] public noncomputable def steps (n : ℕ) : Finset Point :=
  let I := Icc (-n : ℤ) n
  (I ×ˢ I).filter fun v => 0 < length v ∧ length v < n

public theorem mem_steps (n : ℕ) (v : Point) : v ∈ steps n ↔ 0 < length v ∧ length v < n := by
  rw [steps, mem_filter]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  have np : 0 < (n : ℝ) := lt_trans h.1 h.2
  have sq := (Real.sqrt_lt' np).mp h.2
  have in_box (x : ℤ) (b : (x : ℝ) ^ 2 < (n : ℝ) ^ 2) : x ∈ Icc (-n : ℤ) n := by
    have lo : (-n : ℝ) ≤ x := by nlinarith
    have hi : (x : ℝ) ≤ n := by nlinarith
    exact mem_Icc.mpr ⟨by exact_mod_cast lo, by exact_mod_cast hi⟩
  apply mem_product.mpr
  exact ⟨in_box _ (by linarith [sq_nonneg (v.2 : ℝ)]),
    in_box _ (by linarith [sq_nonneg (v.1 : ℝ)])⟩

@[expose] public def affected (S : Finset Point) (v : Point) :=
  S ∪ S.image (fun p => p - v)

@[expose] public def Perfect (R : ℕ) (f : Point → ℝ) : Prop :=
  Signs f ∧ ∀ (g : Point → ℝ), Signs g → ∀ S : Finset Point, (∀ p ∉ S, f p = g p) →
    0 ≤ ∑ v ∈ steps R, ∑ p ∈ affected S v,
      (f p * f (p + v) - g p * g (p + v)) / length v

private lemma cancel (S : Finset Point) (v : Point) (h : Point → ℝ) (zero : ∀ p ∉ S, h p = 0) :
    ∑ p ∈ affected S v, h p = ∑ p ∈ affected S v, h (p + v) := by
  let T := S.image (fun p => p - v)
  have left : ∑ p ∈ S, h p = ∑ p ∈ affected S v, h p :=
    sum_subset subset_union_left (fun p _ => zero p)
  have right : ∑ p ∈ T, h (p + v) = ∑ p ∈ affected S v, h (p + v) := by
    apply sum_subset subset_union_right
    intro p _ hn
    exact zero _ (fun h' => hn (mem_image.mpr ⟨p + v, h', add_sub_cancel_right _ _⟩))
  rw [← left, ← right]
  unfold T
  rw [sum_image (by intro a _ b _ e; exact sub_left_inj.mp e)]
  simp

private lemma compare {a b c d : ℝ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (hc : c = 1 ∨ c = -1) (hd : d = 1 ∨ d = -1) (ab : a ≤ b) :
    (a - c) - (b - d) ≤ a * b - c * d := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> norm_num at *

private def half (n : ℕ) (p : Point) : ℝ := if (n : ℤ) * p.1 ≤ p.2 then 1 else -1

private lemma perfect (R n : ℕ) : Perfect R (half n) := by
  have sign : Signs (half n) := by intro p; unfold half; split <;> simp
  refine ⟨sign, ?_⟩
  intro g hg S agree
  apply sum_nonneg
  intro v hv
  rw [← sum_div]
  refine div_nonneg ?_ ((mem_steps R v).mp hv).1.le
  let h := fun p => half n p - g p
  have eq := cancel S v h (fun p hp => sub_eq_zero.mpr (agree p hp))
  rcases le_total ((n : ℤ) * v.1) v.2 with up | down
  · have inc (p : Point) : half n p ≤ half n (p + v) := by
      simp only [half, Prod.fst_add, Prod.snd_add, mul_add]
      split <;> split <;> norm_num
      omega
    have bound := sum_le_sum (s := affected S v)
      (fun p _ => compare (sign p) (sign (p + v)) (hg p) (hg (p + v)) (inc p))
    rw [sum_sub_distrib, show ∑ p ∈ affected S v, (half n p - g p) =
      ∑ p ∈ affected S v, (half n (p + v) - g (p + v)) from eq, sub_self] at bound
    exact bound
  · have dec (p : Point) : half n (p + v) ≤ half n p := by
      simp only [half, Prod.fst_add, Prod.snd_add, mul_add]
      split <;> split <;> norm_num
      omega
    have bound := sum_le_sum (s := affected S v)
      (fun p _ => compare (sign (p + v)) (sign p) (hg (p + v)) (hg p) (dec p))
    rw [sum_sub_distrib, show ∑ p ∈ affected S v, (half n p - g p) =
      ∑ p ∈ affected S v, (half n (p + v) - g (p + v)) from eq, sub_self] at bound
    simpa only [mul_comm] using bound

public theorem solution : ∃ f : ℕ → Point → ℝ, (∀ n, Perfect 2010 (f n)) ∧
    ∀ m n : ℕ, ∀ v : Point, (∀ p, f m p = f n (p + v)) → m = n := by
  refine ⟨half, perfect 2010, ?_⟩
  intro m n v h
  have hi (x : ℤ) : (n : ℤ) * (x + v.1) ≤ (m : ℤ) * x + v.2 := by
    have a := h (x, (m : ℤ) * x)
    simp only [half, le_refl, ite_true, Prod.fst_add, Prod.snd_add] at a
    split at a <;> first | assumption | norm_num at a
  have lo (x : ℤ) : (m : ℤ) * x - 1 + v.2 < (n : ℤ) * (x + v.1) := by
    have a := h (x, (m : ℤ) * x - 1)
    simp only [half, Prod.fst_add, Prod.snd_add] at a
    split at a <;> split at a <;> first | omega | norm_num at a
  have a := hi 0
  have b := lo 0
  have c := hi 1
  have d := lo 1
  simp only [mul_add, mul_zero, zero_add, mul_one] at a b c d
  omega

end Bariz.Turkey.TST2010.P6
