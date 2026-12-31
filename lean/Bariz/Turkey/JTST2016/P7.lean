module

public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Turkey JBMO Team Selection Test 2016, Problem 7

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1246266p6393971)

## Restatement

Find all pairs of primes $(p,q)$ satisfying
$$
p^3+7q=q^9+5p^2+18p.
$$

## Solution

**Answer.** $(29,3)$.

Put $F(x)=x^3-5x^2-18x$. If $x\ge10$ and $y\ge0$, then
$$
F(x)-F(y)=(x-y)\bigl(x(x-5)+y(x-5)+y^2-18\bigr),
$$
where the second factor is positive.

Suppose $q\ge4$ and put $t=q^3\ge64$. We get
$$
\begin{aligned}
F(t+1)&=t^3-2t^2-25t-22<q^9-7q,\\
F(t+2)&=t^3+t^2-26t-48>q^9-7q.
\end{aligned}
$$
Thus $t+1<p<t+2$, a contradiction.

If $q=2$, then $F(10)<498<F(11)$, which is again impossible.
For $q=3$, we have $F(p)=19662=F(29)$, hence $p=29$. This gives
the required pair. $\square$
-/

namespace Bariz.Turkey.JTST2016.P7

private def F (x : ℤ) : ℤ := x ^ 3 - 5 * x ^ 2 - 18 * x

private lemma compare_at (x y : ℤ) (hx : 10 ≤ x) (hy : 0 ≤ y) :
    (F x < F y ↔ x < y) ∧ (F y < F x ↔ y < x) := by
  let t := x * (x - 5) + y * (x - 5) + y ^ 2 - 18
  have ht : 0 < t := by
    unfold t
    nlinarith [mul_nonneg hy (by linarith : 0 ≤ x - 5)]
  have e : F x - F y = (x - y) * t := by unfold F t; ring
  constructor
  · have e' : F y - F x = (y - x) * t := by linarith
    rw [← sub_pos, e', mul_pos_iff_of_pos_right ht, sub_pos]
  · rw [← sub_pos, e, mul_pos_iff_of_pos_right ht, sub_pos]

private lemma solve (p q : ℤ) (hp : 0 ≤ p) (hq : 2 ≤ q) (h : F p = q ^ 9 - 7 * q) :
    p = 29 ∧ q = 3 := by
  rcases (show q = 2 ∨ q = 3 ∨ 4 ≤ q by omega) with rfl | rfl | high
  · have a := (compare_at 10 p le_rfl hp).1.mp (by rw [h]; decide)
    have b := (compare_at 11 p (by decide) hp).2.mp (by rw [h]; decide)
    omega
  · have e : F p = F 29 := by rw [h]; decide
    have lt := compare_at 29 p (by decide) hp
    omega
  let t := q ^ 3
  have low : 64 ≤ t := by unfold t; exact pow_le_pow_left₀ (by decide : (0 : ℤ) ≤ 4) high 3
  have sub : q ≤ t := by
    unfold t
    nlinarith [mul_nonneg (by omega : 0 ≤ q) (show 0 ≤ q ^ 2 - 1 by nlinarith)]
  have eq : F p = t ^ 3 - 7 * q := by rw [h]; unfold t; ring
  have a : t + 1 < p := by
    apply (compare_at _ _ (by omega : 10 ≤ t + 1) hp).1.mp
    rw [eq]
    unfold F
    nlinarith [sq_nonneg t]
  have b : p < t + 2 := by
    apply (compare_at _ _ (by omega : 10 ≤ t + 2) hp).2.mp
    rw [eq]
    unfold F
    nlinarith
  omega

public theorem solution (p q : ℕ) (_hp : p.Prime) (hq : q.Prime) :
    p ^ 3 + 7 * q = q ^ 9 + 5 * p ^ 2 + 18 * p ↔ p = 29 ∧ q = 3 := by
  constructor
  · intro h
    have cast := congrArg (fun a : ℕ => (a : ℤ)) h
    push_cast at cast
    have := solve p q (by positivity) (by exact_mod_cast hq.two_le) (by unfold F; linarith)
    omega
  · rintro ⟨rfl, rfl⟩
    decide

end Bariz.Turkey.JTST2016.P7
