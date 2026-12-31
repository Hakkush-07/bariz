module

public import Mathlib.Order.Bounds.Defs
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Turkey JBMO Team Selection Test 2012, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h481771p2698633)

## Restatement

Find the greatest positive integer $n$ divisible by every positive integer
$d$ such that $d^3\le n$.

## Solution

**Answer.** $420$.

Let $k$ be the least positive integer with $k^3>n$. If $k\ge14$, put
$a=k-4$. The four numbers $a,a+1,a+2,a+3$ all divide $n$, so
$$
\frac{6n}{a(a+1)(a+2)(a+3)}
=\frac{n}{a}-\frac{3n}{a+1}+\frac{3n}{a+2}-\frac{n}{a+3}
$$
is a positive integer. But
$a(a+1)(a+2)(a+3)>6(a+4)^3>6n$, a contradiction. Indeed, writing
$a=t+10$, the difference in the first inequality is
$t^4+40t^3+539t^2+2498t+696$.

Thus $n<13^3=2197$. If $n>420$, the numbers $1,\ldots,7$ all divide
$n$, so $420\mid n$ and $n\ge840$. Then $8,9$ also divide $n$, giving
$2520\mid n$, impossible. Finally $420$ works since $7^3<420<8^3$
and $\operatorname{lcm}(1,\ldots,7)=420$. $\square$
-/

namespace Bariz.Turkey.JTST2012.P1

@[expose] public def Works (n : ℕ) : Prop := 0 < n ∧ ∀ d : ℕ, 0 < d → d ^ 3 ≤ n → d ∣ n

private lemma fourConsecutive {a n : ℕ} (hn : 0 < n)
    (h₁ : a ∣ n) (h₂ : a + 1 ∣ n) (h₃ : a + 2 ∣ n) (h₄ : a + 3 ∣ n) :
    a * (a + 1) * (a + 2) * (a + 3) ≤ 6 * n := by
  have d : (a : ℤ) * (a + 1) * (a + 2) * (a + 3) ∣ 6 * n := by
    obtain ⟨u, hu⟩ : (a : ℤ) ∣ n := by exact_mod_cast h₁
    obtain ⟨v, hv⟩ : (a : ℤ) + 1 ∣ n := by exact_mod_cast h₂
    obtain ⟨w, hw⟩ : (a : ℤ) + 2 ∣ n := by exact_mod_cast h₃
    obtain ⟨z, hz⟩ : (a : ℤ) + 3 ∣ n := by exact_mod_cast h₄
    refine ⟨u - 3 * v + 3 * w - z, ?_⟩
    linear_combination
      (a + 1 : ℤ) * (a + 2) * (a + 3) * hu -
      3 * a * (a + 2) * (a + 3) * hv +
      3 * a * (a + 1) * (a + 3) * hw -
      a * (a + 1) * (a + 2) * hz
  exact_mod_cast Int.le_of_dvd (by positivity) d

private lemma bound {n : ℕ} (h : Works n) : n < 13 ^ 3 := by
  have ex : ∃ k : ℕ, n < k ^ 3 :=
    ⟨n + 1, Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_self_pow (by decide) _)⟩
  let k := Nat.find ex
  have top : n < k ^ 3 := Nat.find_spec ex
  have div (d : ℕ) (hd : 0 < d) (hk : d < k) : d ∣ n :=
    h.2 d hd (le_of_not_gt (Nat.find_min ex hk))
  by_cases hk : k ≤ 13
  · exact top.trans_le (Nat.pow_le_pow_left hk _)
  let a := k - 4
  have ha : 10 ≤ a := by unfold a; omega
  have he : k = a + 4 := by unfold a; omega
  have hp := fourConsecutive h.1 (div a (by omega) (by omega))
    (div _ (by omega) (by omega)) (div _ (by omega) (by omega)) (div _ (by omega) (by omega))
  have big : 6 * (a + 4) ^ 3 < a * (a + 1) * (a + 2) * (a + 3) := by
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le ha
    rw [ht]
    ring_nf
    omega
  rw [he] at top
  omega

public theorem solution : IsGreatest {n | Works n} 420 := by
  constructor
  · refine ⟨by decide, fun d hd hc => ?_⟩
    have h : d < 8 := by
      by_contra! ht
      have := Nat.pow_le_pow_left ht 3
      omega
    interval_cases d <;> decide
  · intro n hn
    change Works n at hn
    by_contra! ht
    have big : 420 < n := ht
    have d : 420 ∣ n :=
      Nat.lcm_dvd (Nat.lcm_dvd (hn.2 4 (by decide) (by omega)) (hn.2 5 (by decide) (by omega)))
        (Nat.lcm_dvd (hn.2 6 (by decide) (by omega)) (hn.2 7 (by decide) (by omega)))
    have dd : 2520 ∣ n :=
      Nat.lcm_dvd d (Nat.lcm_dvd (hn.2 8 (by decide) (by omega)) (hn.2 9 (by decide) (by omega)))
    have := Nat.le_of_dvd hn.1 dd
    have := bound hn
    omega

end Bariz.Turkey.JTST2012.P1
