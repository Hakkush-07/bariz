module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Ring

/-!
# Turkey JBMO Team Selection Test 2026, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3822399p37946488) ·
[Author's solution](https://hakan-karakus.com/problems#2026-turkiye-jbmo-tst-p2)

## Restatement

Balls numbered $1$ through $2026$ are distributed among $1013$ bags,
two balls in each bag. Aslı colors one ball in each bag blue and the
other red. Let $M$ and $K$ be the sums of the numbers on the blue and
red balls, respectively. Find the least integer $N$ such that, however
the balls are distributed, Aslı can color them so that $|M-K|\le N$.

Proposed by Hakan Karakuş.

## Solution

**Answer.** $1013$.

**Example.** Consider the distribution
$$
\boxed{1,1014}\qquad\boxed{2,1015}\qquad\cdots\qquad\boxed{1013,2026}.
$$
No matter how Aslı colors the balls, $|M-K|$ is a multiple of $1013$. Because there
are an odd number of bags, it is an odd multiple of $1013$, and is therefore at least
$1013$.

**Proof.** Construct a graph with vertex set $\{1,2,\ldots,2026\}$. Join each of the
pairs $(1,2),(3,4),\ldots,(2025,2026)$, and also join the two numbers placed in each
bag. The same edge may be drawn twice. Every vertex then has degree $2$, so the graph
is a union of cycles, each of even length since the edges of the two kinds alternate.
Aslı colors the vertices of each cycle alternately. Each edge $(2k-1,2k)$ contributes
$\pm1$ to $M-K$, so $|M-K|\leq1013$, since there are $1013$ such edges. $\square$

## Formalization

For any odd number $n$ of bags, the answer is $n$.

Join the two balls in each bag, and also join the consecutive pairs
$(1,2),(3,4),\ldots,(2n-1,2n)$. These two matchings form alternating even
cycles, including double edges. Color each cycle alternately. Every consecutive
pair contributes $1$ or $-1$ to the difference, so $|M-K|\le n$.

To specify this coloring, look at the two classes reached by taking two steps
at a time around each cycle. Color the class containing the smallest label blue.

Conversely, pair each $i$ with $i+n$ for $1\le i\le n$. Every bag contributes
$\pm n$. An odd number of such contributions cannot sum to zero, so the
absolute difference is at least $n$.
-/

open Function Finset

namespace Bariz.Turkey.JTST2026.P2

variable {n m : ℕ}

/-- A bijection from bag positions to balls. Index i has label i+1. -/
public abbrev Bags (n : ℕ) := Fin n × Fin 2 ≃ Fin (n * 2)

@[expose] public def Valid (b : Bags n) (blue : Fin (n * 2) → Bool) : Prop :=
  ∀ i, blue (b (i, 0)) ≠ blue (b (i, 1))

@[expose] public def signed (blue : Fin m → Bool) (i : Fin m) : ℤ :=
  if blue i then i.val + 1 else -(i.val + 1 : ℤ)

@[expose] public def difference (blue : Fin m → Bool) : ℤ :=
  ∑ i, signed blue i

@[expose] public def Guaranteed (n : ℕ) (N : ℤ) : Prop :=
  ∀ b : Bags n, ∃ blue, Valid b blue ∧ |difference blue| ≤ N

/-- Two steps at a time around an alternating cycle can never reach the
partner given by a single step. Strip one step from each end. -/
lemma no_return (a b : Fin m → Fin m) (ha : Involutive a) (hb : Involutive b)
    (na : ∀ x, a x ≠ x) (nb : ∀ x, b x ≠ x) (k : ℕ) (x : Fin m) :
    (a ∘ b)^[k] x ≠ a x := by
  induction k using Nat.twoStepInduction generalizing x with
  | zero => exact (na x).symm
  | one => exact fun e => nb x (ha.injective e)
  | more k ih _ =>
    intro eq
    apply ih ((a ∘ b) x)
    apply (ha.injective.comp hb.injective)
    rw [iterate_succ_apply, iterate_succ_apply'] at eq
    rw [eq]
    simp only [comp_apply, ha _, hb _]

/-- The smallest label in the orbit under two-step moves. -/
noncomputable def root (c : Fin m → Fin m) (x : Fin m) :=
  sInf (Set.range fun k : ℕ => (c^[k] x).val)

lemma root_shift {c : Fin m → Fin m} (hc : Injective c) (x : Fin m) :
    root c (c x) = root c x := by
  unfold root
  congr 1
  ext j
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k + 1, rfl⟩
  · rintro ⟨k, rfl⟩
    obtain ⟨l, hl, ret⟩ := hc.mem_periodicPts x
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
    change c^[l + 1] x = x at ret
    exact ⟨k + l, by dsimp only; rw [iterate_add_apply, ← iterate_succ_apply, ret]⟩

lemma alternating (a b : Fin m → Fin m) (ha : Involutive a) (hb : Involutive b)
    (na : ∀ x, a x ≠ x) (nb : ∀ x, b x ≠ x) :
    ∃ f : Fin m → Bool, (∀ x, f x ≠ f (a x)) ∧ ∀ x, f x ≠ f (b x) := by
  let c := a ∘ b
  have inj : Injective c := ha.injective.comp hb.injective
  have diff (x : Fin m) : root c x ≠ root c (a x) := by
    have reach (y : Fin m) : ∃ k, (c^[k] y).val = root c y :=
      Nat.sInf_mem (Set.range_nonempty _)
    obtain ⟨i, hi⟩ := reach x
    obtain ⟨j, hj⟩ := reach (a x)
    intro h
    have eq : c^[i] x = c^[j] (a x) := Fin.ext (hi.trans (h.trans hj.symm))
    rcases le_total j i with le | le
    · rw [← Nat.add_sub_of_le le, iterate_add_apply] at eq
      exact no_return a b ha hb na nb (i - j) x (inj.iterate j eq)
    · rw [← Nat.add_sub_of_le le, iterate_add_apply] at eq
      exact no_return a b ha hb na nb (j - i) (a x) ((inj.iterate i eq.symm).trans (ha x).symm)
  have flip (x : Fin m) :
      decide (root c x < root c (a x)) ≠ decide (root c (a x) < root c x) := by
    rcases (diff x).lt_or_gt with h | h <;> simp [h, h.not_gt]
  refine ⟨fun x => decide (root c x < root c (a x)), ?_, ?_⟩
  · intro x
    dsimp only
    rw [ha x]
    exact flip x
  · intro x
    have e := root_shift inj (b x)
    rw [show c (b x) = a x by simp [c, hb x]] at e
    dsimp only
    rw [← e, show a (b x) = c x from rfl, root_shift inj]
    exact flip x

def partner (b : Bags n) (x : Fin (n * 2)) := b ((b.symm x).1, (b.symm x).2.rev)

lemma partner_pair (b : Bags n) : Involutive (partner b) := by
  intro x
  simp [partner]

lemma partner_ne (b : Bags n) (x) : partner b x ≠ x := by
  obtain ⟨⟨i, j⟩, rfl⟩ := b.surjective x
  simp only [partner, Equiv.symm_apply_apply, ne_eq, Equiv.apply_eq_iff_eq, Prod.mk.injEq]
  have : ∀ j : Fin 2, j.rev ≠ j := by decide
  exact fun h => this j h.2

lemma valid_of_flip (b : Bags n) (f : Fin (n * 2) → Bool)
    (h : ∀ x, f x ≠ f (partner b x)) : Valid b f := by
  intro i
  simpa only [partner, Equiv.symm_apply_apply, show (0 : Fin 2).rev = 1 by decide]
    using h (b (i, 0))

lemma regroup (b : Bags n) (f : Fin (n * 2) → Bool) :
    difference f = ∑ i, (signed f (b (i, 0)) + signed f (b (i, 1))) := by
  rw [difference, ← b.sum_comp, Fintype.sum_prod_type]
  simp_rw [Fin.sum_univ_two]

/-- The consecutive pairs each contribute exactly 1 in absolute value. -/
lemma upper_bound (n : ℕ) : Guaranteed n n := by
  intro b
  let a : Bags n := finProdFinEquiv
  obtain ⟨f, ha, hb⟩ := alternating (partner a) (partner b) (partner_pair a) (partner_pair b)
    (partner_ne a) (partner_ne b)
  refine ⟨f, valid_of_flip b f hb, ?_⟩
  have unit (i : Fin n) : |signed f (a (i, 0)) + signed f (a (i, 1))| = 1 := by
    have ne := valid_of_flip a f ha i
    cases h : f (a (i, 0)) <;> cases k : f (a (i, 1)) <;>
      rw [h, k] at ne <;> try contradiction
    all_goals simp only [signed, h, k, Bool.false_eq_true, ↓reduceIte]
    all_goals simp [a, finProdFinEquiv_apply_val]
    ring_nf; norm_num
  rw [regroup a]
  apply (abs_sum_le_sum_abs _ _).trans
  simp [unit]

/-- In the extremal distribution the labels in each bag differ by n. -/
def opposite (n : ℕ) : Bags n :=
  ((Equiv.prodComm (Fin n) (Fin 2)).trans finProdFinEquiv).trans (finCongr (Nat.mul_comm 2 n))

lemma lower_bound (hn : Odd n) {N : ℤ} (h : Guaranteed n N) : (n : ℤ) ≤ N := by
  obtain ⟨f, valid, bound⟩ := h (opposite n)
  let sign (i : Fin n) : ℤ := if f (opposite n (i, 0)) then 1 else 0
  have pair (i : Fin n) :
      signed f (opposite n (i, 0)) + signed f (opposite n (i, 1)) = n * (1 - 2 * sign i) := by
    have ne := valid i
    cases h : f (opposite n (i, 0)) <;> cases k : f (opposite n (i, 1)) <;>
      rw [h, k] at ne <;> try contradiction
    all_goals simp only [signed, sign, h, k, Bool.false_eq_true, ↓reduceIte]
    all_goals simp [opposite, finProdFinEquiv_apply_val]
    ring
  rw [regroup (opposite n)] at bound
  simp_rw [pair] at bound
  rw [← mul_sum, sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, abs_mul, Nat.abs_cast] at bound
  have one : (1 : ℤ) ≤ |(n : ℤ) - 2 * ∑ i, sign i| := by
    obtain ⟨k, hk⟩ := hn
    rw [abs_eq_max_neg, le_max_iff]
    omega
  exact (le_mul_of_one_le_right (by omega) one).trans bound

public theorem odd_bags (hn : Odd n) : IsLeast {N | Guaranteed n N} (n : ℤ) :=
  ⟨upper_bound n, fun _ h => lower_bound hn h⟩

public theorem solution : IsLeast {N | Guaranteed 1013 N} 1013 :=
  odd_bags (n := 1013) ⟨506, rfl⟩

end Bariz.Turkey.JTST2026.P2
