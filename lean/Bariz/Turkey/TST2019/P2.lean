module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Turkey Team Selection Test 2019, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1810175p12054774)

## Restatement

Let $(a_n)$ be a sequence of integers with $a_1=1$, $a_2=2$ and
$$
a_{n+2}=a_{n+1}^2+(n+2)a_{n+1}-a_n^2-na_n
$$
for all $n\ge1$.

a) Prove that infinitely many primes divide at least one term of the sequence.

b) Find three distinct primes that divide no term of the sequence.

## Solution

Put $b_n=a_{n+1}-a_n(a_n+n)$. The recurrence gives $b_{n+1}=b_n$ and
$b_1=0$, so
$$
a_{n+1}=a_n(a_n+n).
$$

**a)** In particular $a_n$ is positive and divides every later term.
If only finitely many primes occurred, there would be an $N$ such that
all of them divide $a_N$. Take $m=Na_N+1$. A prime factor of $a_m+m$
divides $a_{m+1}$, so it divides both $a_N$ and $a_m$. It must then
divide $m$, which is impossible.

**b)** The primes $3,5,19$ work. The first residues modulo $3$ and $5$
repeat in blocks $(1,2,2)$ and $(1,2,3,3,1)$, respectively.
Modulo $19$, the first five residues are $1,2,8,12,2$, followed by the block
$$
14,14,9,1,10,10,1,13,15,17,12,13,10,14,6,4,5,2,12.
$$
The next residue is again $14$. In each case the block repeats since
both $n$ and $a_n$ return to the same residues and together determine
the next residue. $\square$
-/

namespace Bariz.Turkey.TST2019.P2

/-- The index of u starts at zero, so that u n represents a_{n+1}. -/
private def u : ℕ → ℕ
  | 0 => 1
  | n + 1 => u n * (u n + (n + 1))

private lemma pos (n : ℕ) : 0 < u n := by
  induction n with
  | zero => exact Nat.one_pos
  | succ n ih => rw [u]; positivity

private lemma chain {m n : ℕ} (h : m ≤ n) : u m ∣ u n := by
  induction n, h using Nat.le_induction with
  | base => exact dvd_rfl
  | succ n _ ih => rw [u]; exact dvd_mul_of_dvd_left ih _

private lemma infinitely_many : {p : ℕ | p.Prime ∧ ∃ i, p ∣ u i}.Infinite := by
  intro finite
  let S := {p : ℕ | p.Prime ∧ ∃ i, p ∣ u i}
  have witnesses : ∀ p ∈ S, ∃ i, p ∣ u i := fun _ hp => hp.2
  choose! index h using witnesses
  obtain ⟨N, upper⟩ := (finite.image index).bddAbove
  have common {p} (hp : p ∈ S) : p ∣ u N :=
    (h p hp).trans (chain (upper (Set.mem_image_of_mem _ hp)))
  let m := (N + 1) * u N
  have le : N < m := Nat.le_mul_of_pos_right _ (pos N)
  obtain ⟨p, hp, d⟩ := Nat.exists_prime_and_dvd
    (show u m + (m + 1) ≠ 1 by have := pos m; omega)
  have occurs : p ∈ S := ⟨hp, m + 1, by rw [u]; exact dvd_mul_of_dvd_right d _⟩
  have base := common occurs
  have one := (Nat.dvd_add_iff_right (base.trans (chain le.le))).mpr d
  exact hp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_right base (N + 1))).mpr one)

/-- Compute residues without ever constructing the large terms. -/
private def residue (p : ℕ) : ℕ → ℕ
  | 0 => 1 % p
  | n + 1 => (residue p n * (residue p n + (n + 1))) % p

private lemma agree (p n : ℕ) : residue p n = u n % p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [residue, ih, u, Nat.mod_mul_mod, ← Nat.mul_mod_mod, Nat.mod_add_mod, Nat.mul_mod_mod]

private lemma avoids (p k : ℕ) (hp : 0 < p)
    (repeatBlock : residue p (k + p) = residue p k)
    (first : ∀ i : Fin (k + p), residue p i ≠ 0) (n : ℕ) : ¬p ∣ u n := by
  have periodic (m : ℕ) (hm : k ≤ m) : residue p (m + p) = residue p m := by
    induction m, hm using Nat.le_induction with
    | base => exact repeatBlock
    | succ m _ ih =>
      rw [Nat.succ_add, residue, residue, ih, add_right_comm m p 1,
        ← add_assoc, mul_add, Nat.add_mul_mod_self_right]
  rw [Nat.dvd_iff_mod_eq_zero, ← agree p n]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases lt : n < k + p
    · exact first ⟨n, lt⟩
    · have e := periodic (n - p) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at e
      rw [e]
      exact ih (n - p) (by omega)

private lemma exceptions (n : ℕ) : ¬3 ∣ u n ∧ ¬5 ∣ u n ∧ ¬19 ∣ u n :=
  ⟨avoids 3 0 (by decide) (by decide) (by decide) n,
   avoids 5 0 (by decide) (by decide) (by decide) n,
   avoids 19 5 (by decide) (by decide) (by decide) n⟩

public theorem solution (a : ℕ → ℤ) (first : a 1 = 1) (second : a 2 = 2)
    (step : ∀ n : ℕ, 0 < n → a (n + 2) = a (n + 1) ^ 2 + (n + 2 : ℤ) * a (n + 1)
      - a n ^ 2 - n * a n) :
    {p : ℕ | p.Prime ∧ ∃ i : ℕ, 0 < i ∧ (p : ℤ) ∣ a i}.Infinite ∧
    (3 : ℕ).Prime ∧ (5 : ℕ).Prime ∧ (19 : ℕ).Prime ∧
      ∀ i : ℕ, 0 < i → ¬3 ∣ a i ∧ ¬5 ∣ a i ∧ ¬19 ∣ a i := by
  have mul (n : ℕ) (hn : 1 ≤ n) : a (n + 1) = a n * (a n + n) := by
    induction n, hn using Nat.le_induction with
    | base => rw [second, first]; simp
    | succ n _ ih =>
      rw [step n (by omega), ih]
      push_cast
      ring
  have eq (n : ℕ) : a (n + 1) = ↑(u n) := by
    induction n with
    | zero => simpa [u] using first
    | succ n ih => rw [mul (n + 1) (by omega), ih, u]; push_cast; rfl
  refine ⟨infinitely_many.mono ?_, by decide, by decide, by decide, ?_⟩
  · rintro p ⟨hp, i, hi⟩
    refine ⟨hp, i + 1, by omega, ?_⟩
    rwa [eq, Int.natCast_dvd_natCast]
  · rintro (_ | i) hi
    · omega
    · rw [eq]
      exact_mod_cast exceptions i

end Bariz.Turkey.TST2019.P2
