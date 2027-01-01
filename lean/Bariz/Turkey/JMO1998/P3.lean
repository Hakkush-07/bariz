module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Turkey Junior Mathematical Olympiad 1998, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h517014p2908452)

## Restatement

Call a positive integer good if it is divisible by the square of each of
its prime factors. Prove that there are infinitely many pairs of consecutive
good numbers.

## Solution

Every positive square is good, and a product of good numbers is good
since any prime dividing it divides one of its factors. We start with
$8$ and $9$. Given a pair $a,a+1$, form
$$
4a(a+1),\qquad 4a(a+1)+1=(2a+1)^2.
$$
Both numbers are good, and the first exceeds $a$. Iterating gives
infinitely many distinct pairs. $\square$
-/

namespace Bariz.Turkey.JMO1998.P3

public def Good (a : ℕ) : Prop := 0 < a ∧ ∀ p : ℕ, p.Prime → p ∣ a → p ^ 2 ∣ a

private lemma square {a : ℕ} (ha : 0 < a) : Good (a ^ 2) :=
  ⟨Nat.pow_pos ha, fun _ hp hd ↦ pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hd) 2⟩

private lemma product {a b : ℕ} (ha : Good a) (hb : Good b) : Good (a * b) := by
  refine ⟨Nat.mul_pos ha.1 hb.1, fun p hp hd ↦ ?_⟩
  rcases hp.dvd_mul.mp hd with h | h
  · exact dvd_mul_of_dvd_left (ha.2 p hp h) _
  · exact dvd_mul_of_dvd_right (hb.2 p hp h) _

public theorem solution : {a : ℕ | Good a ∧ Good (a + 1)}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro n
  induction n with
  | zero =>
    refine ⟨8, ⟨⟨by decide, fun p hp hd ↦ ?_⟩, square (by decide : 0 < 3)⟩, by decide⟩
    have d := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 3 from hd)
    exact (pow_dvd_pow_of_dvd d 2).trans (by decide)
  | succ n ih =>
    obtain ⟨a, ⟨ha, hb⟩, gt⟩ := ih
    refine ⟨4 * a * (a + 1), ⟨product (product (square (by decide : 0 < 2)) ha) hb,
      ?_⟩, ?_⟩
    · rw [show 4 * a * (a + 1) + 1 = (2 * a + 1) ^ 2 by ring]
      exact square (by omega)
    · nlinarith

end Bariz.Turkey.JMO1998.P3
