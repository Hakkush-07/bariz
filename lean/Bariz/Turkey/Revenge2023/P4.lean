module

public import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Turkey Olympic Revenge 2023, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3027074p27225693)

## Restatement

Find all functions $f:\mathbb Z\to\mathbb Z$ for which
$f(x)^2+2xf(y)+y^2$ is a perfect square for all integers $x,y$.

Proposed by Barış Koyuncu

## Solution

**Answer.** $f(x)=\pm cx$ for a fixed integer $c$, where we may choose the sign
independently at each $x$. Indeed, we then get $(cx\pm y)^2$.

Let $c=f(1)$. If $c=0$, putting $y=1$ shows that $f(x)^2+1$ is a square,
so $f(x)=0$ for every $x$.

Suppose $c\ne0$. There are arbitrarily large primes $p\equiv1\pmod{2|c|}$.
Write $p=2cu+1$. Putting $(x,y)=(u,1)$ gives
$$
(t-f(u))(t+f(u))=p
$$
for some integer $t$. Thus $f(u)=\pm(p-1)/2=\pm cu$.

Now fix $x$. Putting $y=u$ gives
$$
s^2-(u\pm cx)^2=f(x)^2-c^2x^2.
$$
If the right hand side is nonzero, it has only finitely many factorizations,
so $u\pm cx$ is bounded. But $|u|$ can be arbitrarily large. Hence
$f(x)^2=c^2x^2$, as desired. $\square$
-/

namespace Bariz.Turkey.Revenge2023.P4

private lemma prime_factors {a b : ℤ} {p : ℕ} (hp : p.Prime) (he : a * b = p) :
    a - b = (p : ℤ) - 1 ∨ a - b = -((p : ℤ) - 1) := by
  have d := congrArg Int.natAbs he
  rw [Int.natAbs_mul, Int.natAbs_natCast] at d
  have unit : a.natAbs = 1 ∨ b.natAbs = 1 := by
    rcases (Nat.dvd_prime hp).mp (show a.natAbs ∣ p from ⟨_, d.symm⟩) with h | h
    · exact Or.inl h
    rw [h] at d
    exact Or.inr (Nat.eq_of_mul_eq_mul_left hp.pos (d.trans (mul_one p).symm))
  rcases unit with h | h
  · rcases Int.natAbs_eq_iff.mp h with rfl | rfl <;> simp at he <;> omega
  · rcases Int.natAbs_eq_iff.mp h with rfl | rfl <;> simp at he <;> omega

private lemma large_inputs (f : ℤ → ℤ)
    (h : ∀ x y, ∃ s : ℤ, f x ^ 2 + 2 * x * f y + y ^ 2 = s ^ 2)
    (hc : f 1 ≠ 0) (B : ℕ) : ∃ u : ℤ, B < u.natAbs ∧
      (f u = f 1 * u ∨ f u = -(f 1 * u)) := by
  obtain ⟨p, hp, big, hmod⟩ := Nat.exists_prime_gt_modEq_one
    ((2 * f 1).natAbs * B + 1) (Int.natAbs_ne_zero.mpr (mul_ne_zero (by decide : (2 : ℤ) ≠ 0) hc))
  obtain ⟨u, hu⟩ := Int.natAbs_dvd.mp (Nat.modEq_iff_dvd.mp hmod.symm)
  rw [Nat.cast_one] at hu
  have large : B < u.natAbs := by
    by_contra! hb
    have := Nat.mul_le_mul_left (2 * f 1).natAbs hb
    rw [← Int.natAbs_mul, ← hu] at this
    omega
  obtain ⟨t, ht⟩ := h u 1
  have e : (t + f u) * (t - f u) = (p : ℤ) := by linarith
  refine ⟨u, large, ?_⟩
  rcases prime_factors hp e with h1 | h1
  · left; linarith
  · right; linarith

private lemma bounded {s v d : ℤ} (hd : d ≠ 0) (e : s ^ 2 - v ^ 2 = d) :
    v.natAbs ≤ d.natAbs := by
  rw [sq_sub_sq] at e
  have := Int.natAbs_le_of_dvd_ne_zero (show s + v ∣ d from ⟨_, e.symm⟩) hd
  have := Int.natAbs_le_of_dvd_ne_zero
    (show s - v ∣ d from ⟨_, e.symm.trans (mul_comm _ _)⟩) hd
  omega

public theorem solution (f : ℤ → ℤ) :
    (∀ x y, ∃ s : ℤ, f x ^ 2 + 2 * x * f y + y ^ 2 = s ^ 2) ↔
      ∃ c : ℤ, ∀ x, f x = c * x ∨ f x = -(c * x) := by
  constructor
  · intro h
    refine ⟨f 1, fun x => ?_⟩
    by_cases hc : f 1 = 0
    · obtain ⟨s, hs⟩ := h x 1
      rw [hc] at hs
      have e : (s + f x) * (s - f x) = 1 := by linarith
      rw [hc, zero_mul]
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp e with e | e <;> omega
    rw [← sq_eq_sq_iff_eq_or_eq_neg, ← sub_eq_zero]
    by_contra hd
    obtain ⟨u, big, hu⟩ := large_inputs f h hc
      ((f x ^ 2 - (f 1 * x) ^ 2).natAbs + (f 1 * x).natAbs)
    obtain ⟨s, hs⟩ := h x u
    rcases hu with he | he
    · rw [he] at hs
      have := bounded (s := s) (v := u + f 1 * x) hd (by linarith)
      omega
    · rw [he] at hs
      have := bounded (s := s) (v := u - f 1 * x) hd (by linarith)
      omega
  · rintro ⟨c, h⟩ x y
    have e := sq_eq_sq_iff_eq_or_eq_neg.mpr (h x)
    rw [e]
    rcases h y with hy | hy
    · exact ⟨c * x + y, by rw [hy]; ring⟩
    · exact ⟨c * x - y, by rw [hy]; ring⟩

end Bariz.Turkey.Revenge2023.P4
