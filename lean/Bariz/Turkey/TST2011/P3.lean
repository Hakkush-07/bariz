module

public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Abel

/-!
# Turkey Team Selection Test 2011, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h419815p2370448)

## Restatement

Let $A,B$ be sets with $|A|=2011^2$ and $|B|=2010$. Prove that there exists
a symmetric function $f:A\times A\to B$ such that for every $g:A\to B$ there
are distinct $x,y\in A$ with
$$
g(x)=f(x,y)=g(y).
$$

## Solution

Since $2011$ is prime, we can work in the plane over $\mathbb F_{2011}$.
Identify $A$ with the points of this plane and $B$ with $2010$ distinct
slopes. Give each pair of points the slope of their line if it belongs to
$B$, and any fixed value of $B$ otherwise. This defines a symmetric $f$.

Given $g$, take the line of slope $g(x)$ through each point $x$. There
are only $2010\cdot2011$ such lines, fewer than the number of points.
Two distinct points therefore give the same line. Its slope is the common
value we seek. $\square$
-/

namespace Bariz.Turkey.TST2011.P3

open Fintype Function

public theorem solution {A B : Type} [Fintype A] [Fintype B]
    (ha : card A = 2011 ^ 2) (hb : card B = 2010) :
    ∃ f : A → A → B, (∀ x y, f x y = f y x) ∧
      ∀ g : A → B, ∃ x y, x ≠ y ∧ g x = f x y ∧ f x y = g y := by
  let : Fact (Nat.Prime 2011) := ⟨by norm_num⟩
  let : Nonempty B := Fintype.card_pos_iff.mp (by omega)
  let K := ZMod 2011
  let point : A ≃ K × K := equivOfCardEq (by rw [card_prod, ha, ZMod.card])
  obtain ⟨s⟩ : Nonempty (B ↪ K) := Embedding.nonempty_of_card_le (by rw [hb, ZMod.card]; decide)
  let f (x y : A) := invFun s (((point x).2 - (point y).2) / ((point x).1 - (point y).1))
  refine ⟨f, ?_, ?_⟩
  · intro x y
    unfold f
    rw [← neg_sub (point y).2, ← neg_sub (point y).1, neg_div_neg_eq]
  intro g
  let line := fun x => (g x, (point x).2 - s (g x) * (point x).1)
  have small : ¬Injective line := by
    intro h
    have bad := card_le_of_injective line h
    rw [card_prod, ha, hb, ZMod.card] at bad
    exact (by decide : ¬2011 ^ 2 ≤ 2010 * 2011) bad
  obtain ⟨x, y, eq, ne⟩ := not_injective_iff.mp small
  have same : g x = g y := congrArg Prod.fst eq
  have h : (point x).2 - s (g x) * (point x).1 =
      (point y).2 - s (g y) * (point y).1 := congrArg Prod.snd eq
  rw [← same] at h
  have d : (point x).1 ≠ (point y).1 := by
    intro e
    rw [e] at h
    exact ne (point.injective (Prod.ext e (sub_left_inj.mp h)))
  have slope : ((point x).2 - (point y).2) / ((point x).1 - (point y).1) = s (g x) := by
    rw [div_eq_iff (sub_ne_zero.mpr d), mul_sub]
    apply sub_eq_iff_eq_add.mpr
    rw [sub_eq_iff_eq_add.mp h]
    abel
  refine ⟨x, y, ne, ?_⟩
  unfold f
  rw [slope, leftInverse_invFun s.injective]
  exact ⟨rfl, same⟩

end Bariz.Turkey.TST2011.P3
