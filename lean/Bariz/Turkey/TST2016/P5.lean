module

public import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith

/-!
# Turkey Team Selection Test 2016, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1222955p6127369)

## Restatement

Find all functions $f$ from the positive integers to the positive integers
such that, for all positive integers $m,n$,
$$
f(mn)=f(m)f(n)\qquad\text{and}\qquad m+n\mid f(m)+f(n).
$$

## Solution

**Answer.** $f(n)=n^k$ for any odd positive integer $k$.

Clearly $f(1)=1$. Write $f(2)=2^k(2r+1)$ for some $k,r\ge0$.
If $r>0$, then
$$
2r+1\mid f(2r)+f(1)=f(2)f(r)+1,
$$
which is impossible. Thus $f(2)=2^k$. Since $3\mid 2^k+1$, we see
that $k$ is odd.

For any $j\ge0$ we have $f(2^j)=(2^j)^k$. Now
$$
n+2^j\mid f(n)+(2^j)^k,\qquad n+2^j\mid n^k+(2^j)^k,
$$
the latter since $k$ is odd. Thus $f(n)-n^k$ is divisible by arbitrarily
large integers and must be zero.

Conversely, each such power is multiplicative, and $m^k+n^k$ is
divisible by $m+n$ for odd $k$. $\square$
-/

namespace Bariz.Turkey.TST2016.P5

@[expose] public def Solves (f : ℕ → ℕ) : Prop :=
  (∀ n, 0 < n → 0 < f n) ∧ ∀ m n, 0 < m → 0 < n →
    f (m * n) = f m * f n ∧ m + n ∣ f m + f n

variable {f : ℕ → ℕ}

private lemma one (h : Solves f) : f 1 = 1 := by
  have e := (h.2 1 1 one_pos one_pos).1
  rw [one_mul] at e
  exact Nat.mul_left_cancel (h.1 1 one_pos) (by rw [mul_one]; exact e.symm)

private lemma two (h : Solves f) : ∃ k : ℕ, Odd k ∧ f 2 = 2 ^ k := by
  obtain ⟨k, _, ⟨r, rfl⟩, he⟩ := Nat.exists_eq_two_pow_mul_odd (h.1 2 (by decide)).ne'
  have hr : r = 0 := by
    by_contra! pos
    have dvd := (h.2 (2 * r) 1 (by omega) one_pos).2
    rw [one h, (h.2 2 r (by decide) (by omega)).1, he] at dvd
    have bad := (Nat.dvd_add_iff_right
      (dvd_mul_of_dvd_left (dvd_mul_left (2 * r + 1) (2 ^ k)) (f r))).mpr dvd
    have := Nat.eq_one_of_dvd_one bad
    omega
  subst r
  simp only [mul_zero, zero_add, mul_one] at he
  refine ⟨k, ?_, he⟩
  have d := (h.2 2 1 (by decide) one_pos).2
  rw [one h, he] at d
  rcases Nat.even_or_odd k with ⟨j, hj⟩ | ho
  · have a : 2 ^ k ≡ 1 [MOD 3] := by
      rw [hj, ← two_mul, pow_mul]
      simpa using (show 2 ^ 2 ≡ 1 [MOD 3] by decide).pow j
    have bad : 1 + 1 ≡ 0 [MOD 3] :=
      (a.symm.add_right 1).trans (Nat.modEq_zero_iff_dvd.mpr d)
    exact False.elim ((by decide : ¬1 + 1 ≡ 0 [MOD 3]) bad)
  · exact ho

private lemma powers (h : Solves f) {k : ℕ} (he : f 2 = 2 ^ k) (j : ℕ) :
    f (2 ^ j) = (2 ^ j) ^ k := by
  induction j with
  | zero => simp [one h]
  | succ j ih =>
    rw [pow_succ, (h.2 _ _ (by positivity) (by decide)).1, ih, he, mul_pow]

public theorem solution (f : ℕ → ℕ) :
    Solves f ↔ ∃ k : ℕ, Odd k ∧ ∀ n, 0 < n → f n = n ^ k := by
  constructor
  · intro h
    obtain ⟨k, odd, he⟩ := two h
    refine ⟨k, odd, fun n hn => ?_⟩
    let j := f n + n ^ k
    have high : f n + n ^ k < 2 ^ j := Nat.lt_two_pow_self
    have d := (h.2 n (2 ^ j) hn (by positivity)).2
    rw [powers h he] at d
    have e := odd.nat_add_dvd_pow_add_pow n (2 ^ j)
    have mod := (Nat.modEq_zero_iff_dvd.mpr d).trans (Nat.modEq_zero_iff_dvd.mpr e).symm
    exact (Nat.ModEq.add_right_cancel' _ mod).eq_of_lt_of_lt (by omega) (by omega)
  · rintro ⟨k, odd, he⟩
    refine ⟨fun n hn => by rw [he n hn]; positivity, fun m n hm hn => ?_⟩
    rw [he _ (Nat.mul_pos hm hn), he m hm, he n hn, mul_pow]
    exact ⟨rfl, odd.nat_add_dvd_pow_add_pow _ _⟩

end Bariz.Turkey.TST2016.P5
