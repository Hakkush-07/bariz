module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.Linarith

/-!
# Turkey Team Selection Test 1999, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h486990p2728777)

## Restatement

Find all functions $f:\mathbb R\to\mathbb R$ such that the set
$\{f(x)/x:x\ne0\}$ is finite and
$$f(x-1-f(x))=f(x)-x-1$$
for every real $x$.

## Solution

Let $T=\{x-f(x):x\in\mathbb R\}$. Every $t\in T$ satisfies
$f(t-1)=-t-1$, so $(t-1)-f(t-1)=2t$ belongs to $T$ as well.
For $t\ne1$ the ratio $r=f(t-1)/(t-1)$ determines $t$ uniquely, since
$(r+1)(t-1)=-2$. Thus $T$ is finite. A nonzero member of largest absolute
value would contradict closure under doubling. Hence $f(x)=x$ everywhere,
and this function indeed satisfies both conditions. $\square$
-/

namespace Bariz.Turkey.TST1999.P3

public theorem solution (f : ℝ → ℝ) :
    (({r | ∃ x ≠ 0, f x / x = r} : Set ℝ).Finite ∧
      ∀ x, f (x - 1 - f x) = f x - x - 1) ↔ ∀ x, f x = x := by
  constructor
  · rintro ⟨hf, h⟩ x
    let T := Set.range (fun y => y - f y)
    have eq (t : ℝ) (ht : t ∈ T) : f (t - 1) = -t - 1 := by
      obtain ⟨y, rfl⟩ := ht
      rw [sub_right_comm, h]
      linarith
    have finite : T.Finite := by
      refine ((hf.image (fun r => 1 - 2 / (r + 1))).insert 1).subset ?_
      intro t ht
      by_cases e : t = 1
      · exact Or.inl e
      have ne := sub_ne_zero.mpr e
      have prod : (f (t - 1) / (t - 1) + 1) * (t - 1) = -2 := by
        rw [add_mul, div_mul_cancel₀ _ ne, eq t ht]
        linarith
      have nz : f (t - 1) / (t - 1) + 1 ≠ 0 := by
        intro z
        rw [z, zero_mul] at prod
        linarith
      refine Set.mem_insert_of_mem _ ⟨_, ⟨_, ne, rfl⟩, ?_⟩
      have d : 2 / (f (t - 1) / (t - 1) + 1) = 1 - t := by
        apply (div_eq_iff nz).mpr
        linarith only [prod]
      linarith only [d]
    obtain ⟨t, ht, top⟩ := finite.exists_maximalFor (fun t => |t|) T
      ⟨_, Set.mem_range_self x⟩
    have h2 : 2 * t ∈ T := ⟨t - 1, by dsimp; rw [eq t ht]; linarith⟩
    have bound (u : ℝ) (hu : u ∈ T) : |u| ≤ |t| :=
      le_of_not_gt fun lt => lt.not_ge (top hu lt.le)
    have two := bound _ h2
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at two
    have zero : |x - f x| ≤ 0 := by
      linarith only [two, bound _ (Set.mem_range_self x)]
    exact (sub_eq_zero.mp (abs_nonpos_iff.mp zero)).symm
  · intro h
    constructor
    · exact (Set.finite_singleton 1).subset (by
        rintro _ ⟨x, hx, rfl⟩
        change f x / x = 1
        rw [h, div_self hx])
    · intro x
      rw [h, h]
      linarith

end Bariz.Turkey.TST1999.P3
