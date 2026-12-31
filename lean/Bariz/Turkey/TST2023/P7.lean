module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Ring.Int.Defs

/-!
# Turkey Team Selection Test 2023, Problem 7

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3042053p27391395)

## Restatement

An integer sequence $a_1,a_2,\ldots$ is called nice if there exists a
function $f:\mathbb Z_{>0}\to\mathbb Z_{>0}$ such that
$$
a_i\equiv a_j\pmod n\quad\Longleftrightarrow\quad i\equiv j\pmod{f(n)}
$$
for all positive integers $i,j,n$. Find all nice sequences.

## Solution

**Answer.** The arithmetic progressions and the sequences satisfying
$a_{i+2}=a_i$ for every $i$.

Fix $t$. The condition says that $n\mid a_{i+t}-a_i$ if and only if
$f(n)\mid t$. In particular, all the differences $a_{i+t}-a_i$ have
the same positive divisors, so have the same absolute value.
This also holds if one of them is zero, since only zero is divisible
by every positive integer.

Taking $t=1$, we see that any two consecutive differences are equal
or opposite. If they are always equal, we have an arithmetic progression.
If they are opposite somewhere, then $a_{i+2}=a_i$ for some $i$.
Taking $t=2$ now shows this holds for every $i$.

Conversely, for an arithmetic progression of common difference $d$,
take $f(n)=n/\gcd(n,d)$, since $n\mid d(i-j)$ precisely when
$f(n)\mid i-j$. For a sequence repeating every two terms, take
$f(n)=1$ if $a_1\equiv a_2\pmod n$ and $f(n)=2$ otherwise. $\square$
-/

namespace Bariz.Turkey.TST2023.P7

/-- Index from zero throughout. Shifting both indices by one preserves congruence. -/
@[expose] public def Nice (a : ℕ → ℤ) : Prop :=
  ∃ f : ℕ → ℕ, ∀ n, 0 < n → 0 < f n ∧
    ∀ i j : ℕ, a i ≡ a j [ZMOD n] ↔ i ≡ j [MOD f n]

private lemma bound {u v : ℤ} (h : ∀ n : ℕ, 0 < n → ((n : ℤ) ∣ u ↔ (n : ℤ) ∣ v)) :
    u.natAbs ≤ v.natAbs := by
  by_contra! lt
  by_cases zero : v = 0
  · have dv := (h (u.natAbs + 1) (by omega)).mpr (by rw [zero]; exact Int.dvd_zero _)
    have := Int.natAbs_le_of_dvd_ne_zero dv (by omega)
    omega
  have dv := (h u.natAbs (by omega)).mp Int.natAbs_dvd_self
  have := Int.natAbs_le_of_dvd_ne_zero dv zero
  omega

private lemma difference {a : ℕ → ℤ} (ha : Nice a) (i j t : ℕ) :
    a (i + t) - a i = a (j + t) - a j ∨ a (i + t) - a i = -(a (j + t) - a j) := by
  obtain ⟨f, hf⟩ := ha
  have h (n : ℕ) (hn : 0 < n) :
      (n : ℤ) ∣ a (i + t) - a i ↔ (n : ℤ) ∣ a (j + t) - a j := by
    have e (k : ℕ) : (n : ℤ) ∣ a (k + t) - a k ↔ 0 ≡ t [MOD f n] := by
      rw [← Int.modEq_iff_dvd, (hf n hn).2]
      simpa using (Nat.ModEq.refl (n := f n) k).add_iff_left (c := 0) (d := t)
    exact (e i).trans (e j).symm
  exact Int.natAbs_eq_natAbs_iff.mp (le_antisymm (bound h) (bound fun n hn => (h n hn).symm))

private lemma progression {a : ℕ → ℤ} {d : ℤ} (ha : ∀ i, a (i + 1) - a i = d) :
    Nice a := by
  have form (i : ℕ) : a i = a 0 + i * d := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      have := ha i
      omega
  refine ⟨fun n => n / (n : ℤ).gcd d, fun n hn => ⟨?_, ?_⟩⟩
  · have dvd : (n : ℤ).gcd d ∣ n := by exact_mod_cast Int.gcd_dvd_left (n : ℤ) d
    exact Nat.div_pos (Nat.le_of_dvd hn dvd) (Int.gcd_pos_of_ne_zero_left d (by omega))
  intro i j
  rw [form i, form j, ← Int.natCast_modEq_iff, Int.natCast_ediv]
  constructor
  · intro h
    exact (Int.ModEq.add_left_cancel (.refl _) h).cancel_right_div_gcd (by omega)
  · intro h
    apply Int.ModEq.add_left
    have hg := h.mul_right' (c := (n : ℤ).gcd d)
    rw [Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)] at hg
    obtain ⟨c, hc⟩ := Int.gcd_dvd_right (n : ℤ) d
    simpa only [mul_assoc, ← hc] using hg.mul_right c

private lemma repeating {a : ℕ → ℤ} (ha : ∀ i, a (i + 2) = a i) : Nice a := by
  have rep (i : ℕ) : a i = a (i % 2) := by
    induction i using Nat.twoStepInduction with
    | zero => rfl
    | one => rfl
    | more i ih _ => rw [ha i, Nat.add_mod_right, ih]
  refine ⟨fun n => if a 0 ≡ a 1 [ZMOD n] then 1 else 2, fun n _ => ⟨?_, ?_⟩⟩
  · dsimp only
    split <;> decide
  intro i j
  dsimp only
  rw [rep i, rep j]
  split
  · rename_i eq
    have all (k : ℕ) : a 0 ≡ a (k % 2) [ZMOD n] := by
      rcases (show k % 2 = 0 ∨ k % 2 = 1 by omega) with h | h
      · rw [h]
      · rwa [h]
    exact iff_of_true ((all i).symm.trans (all j)) Nat.modEq_one
  · rename_i ne
    change _ ↔ i % 2 = j % 2
    refine ⟨fun h => ?_, fun e => by rw [e]⟩
    by_contra diff
    rcases (show i % 2 = 0 ∧ j % 2 = 1 ∨ i % 2 = 1 ∧ j % 2 = 0 by omega) with
      ⟨hi, hj⟩ | ⟨hi, hj⟩
    · rw [hi, hj] at h
      exact ne h
    · rw [hi, hj] at h
      exact ne h.symm

public theorem solution (a : ℕ → ℤ) :
    Nice a ↔ (∃ d : ℤ, ∀ i, a (i + 1) - a i = d) ∨ ∀ i, a (i + 2) = a i := by
  constructor
  · intro ha
    by_cases eq : ∃ i, a (i + 2) = a i
    · obtain ⟨i, hi⟩ := eq
      right
      intro j
      have := difference ha i j 2
      omega
    left
    refine ⟨a 1 - a 0, fun i => ?_⟩
    induction i with
    | zero => rfl
    | succ i ih =>
      have := difference ha i (i + 1) 1
      have ne : a (i + 1 + 1) ≠ a i := fun e => eq ⟨i, e⟩
      omega
  · rintro (⟨d, hd⟩ | h)
    · exact progression hd
    · exact repeating h

end Bariz.Turkey.TST2023.P7
