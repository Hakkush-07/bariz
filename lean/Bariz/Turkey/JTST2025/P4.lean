module

public import Mathlib.Algebra.Group.Even
public import Mathlib.Data.Nat.Prime.Basic

import Mathlib.Tactic.Ring

/-!
# Turkey JBMO Team Selection Test 2025, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3566401p34801760)

## Restatement

Let $p$ and $q$ be primes. Prove that if $pq(p+1)(q+1)+1$ is a perfect
square, then $pq+1$ is also a perfect square.

## Solution

We prove that the given expression is a square exactly when the primes differ by two.
By symmetry assume $p\le q$. Write the positive square root as $k+1$.
Subtracting one and factoring gives
$$
k(k+2)=pq(p+1)(q+1)=(pq+p)(pq+q).
$$
If $k\le pq$, then $k<pq+p$ and $k+2\le pq+q$, making the left side
too small. If $k\ge pq+q$, then $k\ge pq+p$ and $k+2>pq+q$, making it
too large. Hence $pq<k<pq+q$.

The prime $q$ divides $k(k+2)$. Since $k$ lies strictly between consecutive
multiples of $q$, we must have $q\mid k+2$. Now
$$
pq<k+2\le pq+q+1<pq+2q,
$$
so $k+2=pq+q$. Cancelling this factor gives $k=pq+p$. Thus $q=p+2$ and
$$
pq+1=p(p+2)+1=(p+1)^2.
$$
Conversely, if $q=p+2$, then $pq(p+1)(q+1)+1=(p(p+3)+1)^2$. $\square$
-/

namespace Bariz.Turkey.JTST2025.P4

variable {p q k : ℕ}

/-- Compare the two products one factor at a time. -/
lemma factor_bounds (hp : 2 ≤ p) (le : p ≤ q)
    (h : k * (k + 2) = (p * q + p) * (p * q + q)) :
    p * q < k ∧ k < p * q + q := by
  constructor
  · by_contra! small
    exact h.not_lt (Nat.mul_lt_mul_of_lt_of_le (by omega) (by omega) (by omega))
  · by_contra! large
    exact h.symm.not_lt (Nat.mul_lt_mul_of_le_of_lt (by omega) (by omega) (by omega))

/-- The larger prime divides one of the two factors. Only $k+2$ can
reach the next multiple of $q$ after $pq$. -/
lemma next_multiple (hq : q.Prime) (lo : p * q < k) (hi : k < p * q + q)
    (div : q ∣ k * (k + 2)) : k + 2 = p * q + q := by
  have two := hq.two_le
  rcases hq.dvd_mul.mp div with left | right
  · -- A positive multiple of q cannot lie strictly between 0 and q.
    have dvd := Nat.dvd_sub left (Nat.dvd_mul_left q p)
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt lo) dvd
    omega
  · -- The only positive multiple of q below 2q is q itself.
    have dvd := Nat.dvd_sub right (Nat.dvd_mul_left q p)
    have := Nat.eq_of_dvd_of_lt_two_mul (by omega) dvd (by omega)
    omega

/-- In increasing order, the two primes must differ by two. -/
lemma prime_gap (hp : p.Prime) (hq : q.Prime) (le : p ≤ q)
    (h : IsSquare (p * q * (p + 1) * (q + 1) + 1)) : q = p + 2 := by
  obtain ⟨_ | k, root⟩ := h
  · simp at root
  -- Write the positive square root as k + 1 and subtract 1.
  have product : k * (k + 2) = (p * q + p) * (p * q + q) := by
    apply Nat.add_right_cancel (m := 1)
    calc
      _ = (k + 1) * (k + 1) := by ring
      _ = p * q * (p + 1) * (q + 1) + 1 := root.symm
      _ = _ := by ring
  obtain ⟨lo, hi⟩ := factor_bounds hp.two_le le product
  have div : q ∣ k * (k + 2) := by
    rw [product]
    exact dvd_mul_of_dvd_right (Nat.dvd_add (Nat.dvd_mul_left q p) (Nat.dvd_refl q)) _
  have right := next_multiple hq lo hi div
  rw [← right] at product
  have left := Nat.eq_of_mul_eq_mul_right (by omega) product
  omega

/-- The square condition characterizes twin primes in either order. -/
public theorem square_iff_twin_primes (hp : p.Prime) (hq : q.Prime) :
    IsSquare (p * q * (p + 1) * (q + 1) + 1) ↔ q = p + 2 ∨ p = q + 2 := by
  constructor
  · intro h
    rcases Nat.le_total p q with le | le
    · exact Or.inl (prime_gap hp hq le h)
    · rw [Nat.mul_comm p q, Nat.mul_right_comm (q * p)] at h
      exact Or.inr (prime_gap hq hp le h)
  · rintro (rfl | rfl)
    · exact ⟨p * (p + 3) + 1, by ring⟩
    · exact ⟨q * (q + 3) + 1, by ring⟩

public theorem solution (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (h : IsSquare (p * q * (p + 1) * (q + 1) + 1)) : IsSquare (p * q + 1) := by
  rcases (square_iff_twin_primes hp hq).mp h with rfl | rfl
  · exact ⟨p + 1, by ring⟩
  · exact ⟨q + 1, by ring⟩

end Bariz.Turkey.JTST2025.P4
