module

public import Mathlib.Data.Set.Finite.Basic

import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turkey Mathematical Olympiad 2023, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3221904p29483121)

## Restatement

Prove that there are infinitely many positive integers $k$ for which
$$
\frac{n^2+m^2}{m^4+n}=k
$$
has no solution in positive integers $m,n$.

## Solution

Take $k=3^{2r}$ with $r\ge 1$. We first show that both $m$ and $n$ are
multiples of $k$. Indeed, if $t$ is a power of $3$ dividing both and
$t<k$, write $m=tx$, $n=ty$. Then
$$
x^2+y^2=\frac{k}{t}(t^3x^4+y).
$$
Thus $3\mid x^2+y^2$, so $3\mid x,y$. Starting with $t=1$ and repeating
this step gives the claim.

Now put $m=kx$ and $n=ky$. With $a=3^{3r}x^2$ we get
$$
y(y-1)=a^2-x^2.
$$
Since $0<x^2<a$, the right hand side lies strictly between $a(a-1)$
and $a(a+1)$. This is impossible. $\square$
-/

namespace Bariz.Turkey.MO2023.P1

/-- Cancel one factor of three from both variables. The coefficient of the
fourth power picks up a factor of 27. -/
lemma descent (r c m n : ℕ)
    (eq : n ^ 2 + m ^ 2 = 3 ^ r * (c * m ^ 4 + n)) :
    3 ^ r ∣ m ∧ 3 ^ r ∣ n := by
  induction r generalizing c m n with
  | zero => simp
  | succ r ih =>
    rw [pow_succ' 3 r] at eq ⊢
    have mod3 : (n % 3) ^ 2 % 3 + (m % 3) ^ 2 % 3 ≡ 0 [MOD 3] := by
      unfold Nat.ModEq
      rw [← Nat.pow_mod, ← Nat.pow_mod, ← Nat.add_mod, eq, mul_assoc, Nat.mul_mod_right]
    have check : ∀ a b : Fin 3, a.val ^ 2 % 3 + b.val ^ 2 % 3 ≡ 0 [MOD 3] →
        3 ∣ a.val ∧ 3 ∣ b.val := by decide
    obtain ⟨hn, hm⟩ := check (Fin.ofNat 3 n) (Fin.ofNat 3 m) mod3
    change 3 ∣ n % 3 at hn
    change 3 ∣ m % 3 at hm
    obtain ⟨x, rfl⟩ : 3 ∣ m := by omega
    obtain ⟨y, rfl⟩ : 3 ∣ n := by omega
    have next : y ^ 2 + x ^ 2 = 3 ^ r * (27 * c * x ^ 4 + y) := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 9)
      linarith
    obtain ⟨hx, hy⟩ := ih _ _ _ next
    exact ⟨mul_dvd_mul_left 3 hx, mul_dvd_mul_left 3 hy⟩

lemma gap {a b n : ℕ} (hb : 0 < b) (lt : b < a) (eq : n ^ 2 + b = a ^ 2 + n) :
    False := by
  rcases le_or_gt n a with h | h
  · nlinarith [Nat.mul_le_mul_left a h, Nat.mul_le_mul_right n h]
  · nlinarith [Nat.mul_le_mul_left n (show a + 1 ≤ n by omega)]

public theorem no_solution (r : ℕ) (hr : 0 < r) {m n : ℕ} (hm : 0 < m) :
    n ^ 2 + m ^ 2 ≠ 3 ^ (2 * r) * (m ^ 4 + n) := by
  intro eq
  obtain ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩ := descent (2 * r) 1 m n (by simpa using eq)
  have hx : 0 < x := Nat.pos_of_mul_pos_left hm
  have ha : x ^ 2 < 3 ^ (3 * r) * x ^ 2 :=
    lt_mul_of_one_lt_left (by positivity) (one_lt_pow₀ (by decide) (by omega))
  apply gap (by positivity) ha (n := y)
  apply Nat.eq_of_mul_eq_mul_left (show 0 < (3 ^ (2 * r)) ^ 2 by positivity)
  rw [Nat.mul_comm 2 r, pow_mul] at eq ⊢
  rw [Nat.mul_comm 3 r, pow_mul]
  linarith

public theorem solution :
    Set.Infinite {k : ℕ | 0 < k ∧ ∀ m n : ℕ, 0 < m → 0 < n →
      n ^ 2 + m ^ 2 ≠ k * (m ^ 4 + n)} := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨b, hb⟩
  have h := hb (a := 3 ^ (2 * (b + 1)))
    ⟨by positivity, fun _ _ hm _ => no_solution _ (by omega) hm⟩
  have := (show 2 * (b + 1) < 2 ^ (2 * (b + 1)) from Nat.lt_two_pow_self).trans_le
    (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _)
  omega

end Bariz.Turkey.MO2023.P1
