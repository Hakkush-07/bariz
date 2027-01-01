module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Set.Card
public import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 1998, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h449144p2527889)

## Restatement

Let $a_1=t$ and $a_{n+1}=4a_n(1-a_n)$ for every positive integer $n$.
How many real numbers $t$ give $a_{1998}=0$?

## Solution

Put $P(x)=4x(1-x)$. There are two starting values giving $a_2=0$,
namely $0$ and $1$. Every $u\in[0,1]$ has the two preimages
$$
\frac{1-\sqrt{1-u}}2,\qquad \frac{1+\sqrt{1-u}}2,
$$
both in $[0,1]$ and distinct except when $u=1$. The set of starting
values giving $a_n=0$ always contains $1$ for $n\ge2$. Hence if there
are $N_n$ such numbers then $N_{n+1}=2N_n-1$. Starting from $N_2=2$
we get $N_n=2^{n-2}+1$, so the answer is $2^{1996}+1$. $\square$
-/

namespace Bariz.Turkey.TST1998.P2

open Set Function

private noncomputable def P (x : ℝ) := 4 * x * (1 - x)
private noncomputable def L (u : ℝ) := (1 - √(1 - u)) / 2
private noncomputable def R (u : ℝ) := (1 + √(1 - u)) / 2

private lemma inv {u : ℝ} (hu : u ≤ 1) : P (L u) = u ∧ P (R u) = u := by
  unfold P L R
  constructor <;> linarith only [Real.sq_sqrt (sub_nonneg.mpr hu)]

private lemma cover {x : ℝ} :
    x = L (P x) ∨ x = R (P x) := by
  have e : 1 - P x = (1 - 2 * x) ^ 2 := by unfold P; ring
  unfold L R
  rw [e, Real.sqrt_sq_eq_abs]
  rcases le_total 0 (1 - 2 * x) with h | h
  · left; rw [abs_of_nonneg h]; ring
  · right; rw [abs_of_nonpos h]; ring

private lemma count_preimage (s : Set ℝ) (hs : s.Finite) (h : ∀ u ∈ s, u ≤ 1)
    (h1 : 1 ∈ s) : (P ⁻¹' s).Finite ∧ (P ⁻¹' s).ncard + 1 = 2 * s.ncard := by
  have eq : P ⁻¹' s = L '' s ∪ R '' s := by
    ext x
    constructor
    · intro hx
      rcases cover (x := x) with e | e
      · exact Or.inl ⟨_, hx, e.symm⟩
      exact Or.inr ⟨_, hx, e.symm⟩
    · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
      · simpa only [mem_preimage, (inv (h _ hu)).1] using hu
      simpa only [mem_preimage, (inv (h _ hu)).2] using hu
  have inter : L '' s ∩ R '' s = {1 / 2} := by
    ext x
    constructor
    · rintro ⟨⟨u, _, e⟩, ⟨v, _, f⟩⟩
      change x = 1 / 2
      unfold L at e
      unfold R at f
      linarith [Real.sqrt_nonneg (1 - u), Real.sqrt_nonneg (1 - v)]
    · rintro rfl
      exact ⟨⟨1, h1, by simp [L]⟩, ⟨1, h1, by simp [R]⟩⟩
  have il : InjOn L s := by
    intro u hu v hv e
    exact (inv (h u hu)).1.symm.trans ((congrArg P e).trans (inv (h v hv)).1)
  have ir : InjOn R s := by
    intro u hu v hv e
    exact (inv (h u hu)).2.symm.trans ((congrArg P e).trans (inv (h v hv)).2)
  rw [eq, two_mul]
  refine ⟨(hs.image L).union (hs.image R), ?_⟩
  have e := ncard_union_add_ncard_inter _ _ (hs.image L) (hs.image R)
  rwa [il.ncard_image, ir.ncard_image, inter, ncard_singleton] at e

private def roots (n : ℕ) := {x : ℝ | P^[n + 1] x = 0}

private lemma count (n : ℕ) :
    (roots n).Finite ∧ (∀ u ∈ roots n, 0 ≤ u ∧ u ≤ 1) ∧
      0 ∈ roots n ∧ 1 ∈ roots n ∧ (roots n).ncard = 2 ^ n + 1 := by
  induction n with
  | zero =>
    have eq : roots 0 = {0, 1} := by
      ext x
      simp [roots, P, sub_eq_zero, @eq_comm ℝ 1]
    rw [eq, ncard_pair zero_ne_one]
    simp
  | succ n ih =>
    obtain ⟨hs, h, h0, h1, card⟩ := ih
    obtain ⟨fin, size⟩ := count_preimage (roots n) hs (fun u hu => (h u hu).2) h1
    have eq : roots (n + 1) = P ⁻¹' roots n := by
      ext x
      exact Iff.rfl
    rw [eq]
    refine ⟨fin, fun u hu => ?_, ?_, ?_, ?_⟩
    · have e := (h (P u) hu).1
      unfold P at e
      constructor <;> by_contra! bad <;> nlinarith
    · simpa [P] using h0
    · simpa [P] using h0
    · rw [pow_succ]; omega

public theorem solution :
    {t : ℝ | (fun x : ℝ => 4 * x * (1 - x))^[1997] t = 0}.ncard = 2 ^ 1996 + 1 :=
  (count 1996).2.2.2.2

end Bariz.Turkey.TST1998.P2
