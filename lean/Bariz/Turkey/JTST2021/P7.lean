module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Turkey JBMO Team Selection Test 2021, Problem 7

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2571259p22074153)

## Restatement

Initially $a_1x^2+b_1x+c_1=0$ is written on a blackboard, where
$a_1,b_1,c_1$ are integers and $(a_1+c_1)b_1>0$. Whenever the equation
$ax^2+bx+c=0$ on the board has a real root, Alice replaces it by
$$
(b+c)x^2+(c+a)x+(a+b)=0.
$$
Prove that Alice stops after finitely many moves.

## Solution

In fact it suffices to have $a_1+b_1+c_1\ne0$, which is clear from
the given sign condition.

Put $s=a+b+c$, $u=2b-a-c$ and $v=a-c$. At each move $s$ doubles,
while $u$ and $v$ simply change sign. On the other hand, if the equation
has a real root $x$, then $b^2-4ac=(2ax+b)^2\ge0$. Hence
$$
4u^2+6v^2-s^2=(2u-s)^2+6(b^2-4ac)\ge0.
$$
Thus $s^2$ cannot exceed the fixed number $4u^2+6v^2$ as long as Alice
can move. But $s^2$ starts positive and quadruples at each step, so she
must eventually stop. $\square$
-/

namespace Bariz.Turkey.JTST2021.P7

public structure Equation where
  a : ℝ
  b : ℝ
  c : ℝ

namespace Equation

@[expose] public def HasRoot (q : Equation) : Prop :=
  ∃ x : ℝ, q.a * x ^ 2 + q.b * x + q.c = 0

@[expose] public noncomputable def step (q : Equation) : Equation :=
  ⟨q.b + q.c, q.c + q.a, q.a + q.b⟩

@[expose] public noncomputable def sum (q : Equation) := q.a + q.b + q.c

private noncomputable def bound (q : Equation) :=
  4 * (2 * q.b - q.a - q.c) ^ 2 + 6 * (q.a - q.c) ^ 2

private lemma necessary (q : Equation) (h : q.HasRoot) : q.sum ^ 2 ≤ q.bound := by
  obtain ⟨x, hx⟩ := h
  have discr : q.b ^ 2 - 4 * q.a * q.c = (2 * q.a * x + q.b) ^ 2 := by
    linear_combination -4 * q.a * hx
  rw [← sub_nonneg]
  have eq : q.bound - q.sum ^ 2 =
      (2 * (2 * q.b - q.a - q.c) - q.sum) ^ 2 + 6 * (q.b ^ 2 - 4 * q.a * q.c) := by
    unfold bound sum
    ring
  rw [eq, discr]
  exact add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _))

private lemma after (q : Equation) (n : ℕ) :
    (step^[n] q).bound = q.bound ∧ (step^[n] q).sum ^ 2 = 4 ^ n * q.sum ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ (4 : ℝ) n]
    have same (r : Equation) : r.step.bound = r.bound := by
      unfold step bound
      dsimp
      ring
    have double (r : Equation) : r.step.sum = 2 * r.sum := by
      unfold step sum
      dsimp
      ring
    rw [same, double, mul_pow, ih.1, ih.2]
    exact ⟨rfl, by ring⟩

public theorem stops (q : Equation) (h : q.sum ≠ 0) :
    ∃ n : ℕ, (∀ m < n, (step^[m] q).HasRoot) ∧ ¬(step^[n] q).HasRoot := by
  classical
  have fail : ∃ n : ℕ, ¬(step^[n] q).HasRoot := by
    obtain ⟨n, gt⟩ := exists_nat_gt (q.bound / q.sum ^ 2)
    have le4 : (n : ℝ) ≤ 4 ^ n := by
      clear gt
      induction n with
      | zero => norm_num
      | succ n ih =>
        rw [Nat.cast_succ, pow_succ]
        have pos : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
        linarith
    have hn := gt.trans_le le4
    refine ⟨n, fun root => ?_⟩
    have le := necessary _ root
    rw [(after q n).1, (after q n).2] at le
    exact (not_lt_of_ge le) ((div_lt_iff₀ (sq_pos_of_ne_zero h)).mp hn)
  exact ⟨Nat.find fail, fun _ hm => not_not.mp (Nat.find_min fail hm), Nat.find_spec fail⟩

end Equation

public theorem solution (a b c : ℤ) (h : 0 < (a + c) * b) :
    let q : Equation := ⟨a, b, c⟩
    ∃ n : ℕ, (∀ m < n, (Equation.step^[m] q).HasRoot) ∧ ¬(Equation.step^[n] q).HasRoot := by
  apply Equation.stops
  have ne : a + b + c ≠ 0 := by
    intro eq
    have e : a + c = -b := by linarith
    rw [e] at h
    nlinarith [sq_nonneg b]
  change (a : ℝ) + b + c ≠ 0
  exact_mod_cast ne

end Bariz.Turkey.JTST2021.P7
