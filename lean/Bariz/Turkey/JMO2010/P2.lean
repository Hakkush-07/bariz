module

public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Turkey Junior Mathematical Olympiad 2010, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h419970p2371576)

## Restatement

How many positive integers $n$ make $(n+15)(n+2010)$ a perfect square?

## Solution

**Answer.** $39$.

Writing the square as $m^2$, we have
$$
(2n+2025-2m)(2n+2025+2m)=1995^2.
$$
Conversely, for positive factors $u<v$ with $uv=1995^2$ we have
$u\equiv v\pmod4$, since $uv\equiv1\pmod4$. Thus
$$
m=\frac{v-u}4,\qquad n=\frac{u+v-4050}4
$$
are integers, and we need only require $u+v>4050$.

As $1995=3\cdot5\cdot7\cdot19$, there are $(3^4-1)/2=40$ pairs.
If $u+v\le4050$, then $(v-u)^2\le4050^2-4\cdot1995^2=482400$.
In fact $u+v\ge3990$, so $u>1647$. The only divisor of $1995^2$
strictly between $1647$ and $1995$ is $1805$, giving $v=2205$.
Hence just one pair must be discarded. $\square$
-/

namespace Bariz.Turkey.JMO2010.P2

open Finset

private def candidates : Finset ℕ :=
  (range 1995).filter fun u => u ∣ 1995 ^ 2 ∧ 4050 < u + 1995 ^ 2 / u

private lemma count : candidates.card = 39 := by decide +kernel

private def value (u : ℕ) := (u + 1995 ^ 2 / u - 4050) / 4

private lemma valid {u : ℕ} (h : u ∈ candidates) :
    0 < value u ∧ ∃ m : ℕ, (value u + 15) * (value u + 2010) =
      m ^ 2 ∧ u + 2 * m = 2 * value u + 2025 := by
  obtain ⟨hu, d, large⟩ := mem_filter.mp h
  have lt := mem_range.mp hu
  let v := 1995 ^ 2 / u
  have prod : u * v = 1995 ^ 2 := Nat.mul_div_cancel' d
  change 4050 < u + v at large
  have par : u % 4 = v % 4 ∧ u % 2 = 1 := by
    have H := congrArg (· % 4) prod
    change u * v % 4 = 1 at H
    rw [Nat.mul_mod] at H
    have h₁ := Nat.mod_lt u (by decide : 0 < 4)
    have h₂ := Nat.mod_lt v (by decide : 0 < 4)
    have h₃ : u % 4 = v % 4 ∧ u % 4 % 2 = 1 := by
      interval_cases u % 4 <;> interval_cases v % 4 <;> norm_num at H <;> decide
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4)] at h₃
    exact h₃
  have eq : 4 * value u + 4050 = u + v := by
    change 4 * ((u + v - 4050) / 4) + 4050 = u + v
    omega
  have em : 4 * ((v - u) / 4) + u = v := by omega
  refine ⟨by omega, (v - u) / 4, ?_, by omega⟩
  generalize (v - u) / 4 = m at em ⊢
  nlinarith only [prod, congrArg (· ^ 2) eq,
    congrArg (· ^ 2) em, congrArg (· * u) em]

private lemma injective {u w : ℕ} (hu : u ∈ candidates) (hw : w ∈ candidates)
    (h : value u = value w) : u = w := by
  obtain ⟨_, a, ae, ha⟩ := valid hu
  obtain ⟨_, b, be, hb⟩ := valid hw
  rw [h] at ae
  have := (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp (ae.symm.trans be)
  omega

private lemma onto {n m : ℕ} (hn : 0 < n) (h : (n + 15) * (n + 2010) = m ^ 2) :
    ∃ u ∈ candidates, value u = n := by
  let u := 2 * n + 2025 - 2 * m
  let v := 2 * n + 2025 + 2 * m
  have lt : 2 * m < 2 * n + 2025 := by nlinarith
  have he : u + 2 * m = 2 * n + 2025 := Nat.sub_add_cancel lt.le
  have eq : u * v = 1995 ^ 2 := by
    unfold v
    nlinarith [congrArg (· * m) he, congrArg (· * n) he]
  have hu : 0 < u := by omega
  have hv : 1995 ^ 2 / u = v := by rw [← eq, Nat.mul_div_cancel_left _ hu]
  have small : u < 1995 := by unfold v at eq; nlinarith
  refine ⟨u, mem_filter.mpr ⟨mem_range.mpr small, ⟨_, eq.symm⟩, ?_⟩, ?_⟩
  · rw [hv]
    unfold v
    omega
  · unfold value
    rw [hv]
    unfold v
    omega

public theorem solution :
    Nat.card {n : ℕ // 0 < n ∧ ∃ m : ℕ, (n + 15) * (n + 2010) = m ^ 2} = 39 := by
  let f : ↥candidates → {n : ℕ // 0 < n ∧ ∃ m : ℕ, (n + 15) * (n + 2010) = m ^ 2} :=
    fun u => ⟨value u, by
      obtain ⟨hn, m, hm, _⟩ := valid u.property
      exact ⟨hn, m, hm⟩⟩
  have bij : Function.Bijective f := by
    constructor
    · exact fun u w e => Subtype.ext (injective u.property w.property (congrArg Subtype.val e))
    · rintro ⟨n, hn, m, hm⟩
      obtain ⟨u, h, e⟩ := onto hn hm
      exact ⟨⟨u, h⟩, Subtype.ext e⟩
  rw [← Nat.card_congr (Equiv.ofBijective f bij), Nat.card_eq_fintype_card, Fintype.card_coe, count]

end Bariz.Turkey.JMO2010.P2
