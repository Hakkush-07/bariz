module

public import Mathlib.Data.Int.Basic
public import Mathlib.Order.Bounds.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

/-!
# Turkey Team Selection Test 2010, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h364704p2004370)

## Restatement

Find the smallest positive integer $n$ for which there exists an integer
$0\le k<n$ such that
$$
\frac{a^m+3^m}{a^2-3a+1}
$$
is never an integer when $a$ runs through all integers congruent to $k$
modulo $n$ and $m$ runs through all positive integers.

## Solution

**Answer.** $11$.

If $a\equiv5\pmod{11}$, the denominator is divisible by $11$. Were the
numerator also divisible by $11$, we would have $5^m\equiv-3^m\pmod{11}$.
Raising this to the fifth power gives $1\equiv-1\pmod{11}$, a contradiction.

For the reverse bound, the following pairs $(a,m)$ all give integer values.
$$
\begin{gathered}
(-5,20),(-4,14),(-3,1),(-1,2),(0,1),(1,1),(2,1),\\
(3,1),(4,2),(6,9),(7,2),(8,20),(12,9).
\end{gathered}
$$
For each modulus from $1$ to $10$ the first coordinates cover every
residue class, as one checks directly. $\square$
-/

namespace Bariz.Turkey.TST2010.P4

@[expose] public def Works (n : ℕ) : Prop :=
  ∃ k : ℕ, k < n ∧ ∀ a : ℤ, (n : ℤ) ∣ a - k → ∀ m : ℕ, 0 < m →
    ¬ (a ^ 2 - 3 * a + 1) ∣ a ^ m + 3 ^ m

private def examples : List (ℤ × ℕ) :=
  [(-5,20), (-4,14), (-3,1), (-1,2), (0,1), (1,1), (2,1),
    (3,1), (4,2), (6,9), (7,2), (8,20), (12,9)]

private lemma values : ∀ t ∈ examples, 0 < t.2 ∧
    t.1 ^ 2 - 3 * t.1 + 1 ∣ t.1 ^ t.2 + 3 ^ t.2 := by decide

private lemma coverage : ∀ n k : Fin 11, k < n →
    ∃ t ∈ examples, (n.val : ℤ) ∣ t.1 - k.val := by decide

public theorem solution : IsLeast {n | Works n} 11 := by
  constructor
  · refine ⟨5, by decide, ?_⟩
    intro a ha m _ h
    have z := (ZMod.intCast_zmod_eq_zero_iff_dvd (a - 5) 11).mpr (by simpa using ha)
    push_cast at z
    have eq := sub_eq_zero.mp z
    have hd : (11 : ℤ) ∣ a ^ 2 - 3 * a + 1 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mp
      push_cast
      rw [eq]
      decide
    have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mpr (hd.trans h)
    push_cast at hh
    rw [eq] at hh
    have H := congrArg (fun t : ZMod 11 => t ^ 5) (eq_neg_of_add_eq_zero_left hh)
    change ((5 : ZMod 11) ^ m) ^ 5 = (-(3 ^ m)) ^ 5 at H
    rw [(show Odd 5 by decide).neg_pow, pow_right_comm, pow_right_comm (3 : ZMod 11),
      show (5 : ZMod 11) ^ 5 = 1 by decide, show (3 : ZMod 11) ^ 5 = 1 by decide, one_pow] at H
    exact (by decide : (1 : ZMod 11) ≠ -1) H
  · rintro n ⟨k, hk, h⟩
    by_contra! lt
    obtain ⟨t, ht, hd⟩ := coverage ⟨n, lt⟩ ⟨k, hk.trans lt⟩ hk
    exact h t.1 hd t.2 (values t ht).1 (values t ht).2

end Bariz.Turkey.TST2010.P4
