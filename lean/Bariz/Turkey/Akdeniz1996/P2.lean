module

public import Mathlib.Data.Nat.Fib.Basic

/-!
# Akdeniz University Mathematical Olympiad 1996, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1191414p5812796)

## Restatement

Let $u_1=u_2=1$ and $u_{k+2}=u_{k+1}+u_k$ for all $k\ge1$.
Prove that $5\mid u_{5m}$ for every positive integer $m$.

## Solution

In fact, $u_n\mid u_{nm}$ for all positive integers $n,m$.

Set $u_0=0$. For any $k\ge0$, we have
$$
u_{n+k}\equiv u_{n+1}u_k\pmod{u_n}.
$$
Indeed, this holds for $k=0,1$, and both sides satisfy the same recurrence
in $k$. Taking $k=(m-1)n$ and inducting on $m$ gives the claim.

Now $u_5=5$, as desired. $\square$
-/

namespace Bariz.Turkey.Akdeniz1996.P2

variable {u : ℕ → ℕ} (first : u 1 = 1) (second : u 2 = 1)
  (step : ∀ k, 1 ≤ k → u (k + 2) = u (k + 1) + u k)
include first second step

private lemma fibonacci (n : ℕ) (hn : 0 < n) : u n = Nat.fib n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  induction k using Nat.twoStepInduction with
  | zero => exact first.trans (by decide)
  | one => exact second.trans (by decide)
  | more k left right =>
    rw [step (k + 1) (by omega), Nat.fib_add_two, left (by omega), right (by omega), add_comm]

public lemma divides (n m : ℕ) (hn : 0 < n) (hm : 0 < m) : u n ∣ u (n * m) := by
  rw [fibonacci first second step n hn, fibonacci first second step _ (Nat.mul_pos hn hm)]
  exact Nat.isDvdSequence_fib _ _ (dvd_mul_right n m)

public theorem solution (m : ℕ) (hm : 0 < m) : 5 ∣ u (5 * m) := by
  have h5 : u 5 = 5 := (fibonacci first second step 5 (by decide)).trans (by decide)
  simpa only [h5] using divides first second step 5 m (by decide) hm

end Bariz.Turkey.Akdeniz1996.P2
