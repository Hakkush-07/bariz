module

public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Turkey Junior Mathematical Olympiad 2021, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2752323p24036781)

## Restatement

Find all pairs of positive integers $(m,n)$ for which both $\frac{3n^2}{m}$ and
$\sqrt{n^2+m}$ are integers.

## Solution

Write $3n^2=km$ and $n^2+m=s^2$. Multiplying the latter equality by
$k^2$, we obtain
$$
(ks)^2=n^2(k^2+3k).
$$
Thus $n\mid ks$, so $k^2+3k$ is a square. But $k\ge1$ and
$$
(k+1)^2\le k^2+3k<(k+2)^2.
$$
It follows that $k^2+3k=(k+1)^2$, giving $k=1$ and $m=3n^2$.
Conversely, every pair $(3n^2,n)$ works, as the two expressions are
$1$ and $2n$. $\square$
-/

namespace Bariz.Turkey.JMO2021.P1

private lemma consecutive {k t : ℕ} (hk : 0 < k) (e : t ^ 2 = k ^ 2 + 3 * k) :
    k = 1 := by
  have lower : k < t := by
    by_contra! h
    nlinarith [Nat.pow_le_pow_left h 2]
  have upper : t < k + 2 := by
    by_contra! h
    nlinarith [Nat.pow_le_pow_left h 2]
  have eq : t = k + 1 := by omega
  rw [eq] at e
  nlinarith

public theorem solution {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (m ∣ 3 * n ^ 2 ∧ ∃ s : ℕ, n ^ 2 + m = s ^ 2) ↔ m = 3 * n ^ 2 := by
  constructor
  · rintro ⟨⟨k, hk⟩, s, hs⟩
    have pos : 0 < k := Nat.pos_of_mul_pos_left (hk ▸ (by positivity : 0 < 3 * n ^ 2))
    have eq : (k * s) ^ 2 = n ^ 2 * (k ^ 2 + 3 * k) := by
      rw [mul_pow, ← hs]
      calc
        _ = n ^ 2 * k ^ 2 + (m * k) * k := by ring
        _ = _ := by rw [← hk]; ring
    have dvd : n ∣ k * s := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp ⟨_, eq⟩
    obtain ⟨t, ht⟩ := dvd
    rw [ht, mul_pow] at eq
    have one := consecutive pos (Nat.eq_of_mul_eq_mul_left (pow_pos hn 2) eq)
    rwa [one, mul_one, eq_comm] at hk
  · rintro rfl
    exact ⟨dvd_refl _, 2 * n, by ring⟩

end Bariz.Turkey.JMO2021.P1
