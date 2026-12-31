module

public import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.ModEq

/-!
# Turkey EGMO Team Selection Test 2024, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3254485p29882973)

## Restatement

Find all functions $f:\mathbb Z_{>0}\to\mathbb Z_{>0}$ satisfying
$$
a-b\mid f(a)-f(b)\quad(a\ne b),\qquad f(\varphi(a))=\varphi(f(a))
$$
for all positive integers $a,b$, where $\varphi$ is Euler's totient function.

## Solution

**Answer.** $f(n)=1$ and $f(n)=n$. Both clearly work.

Since $\varphi(f(1))=f(1)$, we have $f(1)=1$. Now $\varphi(f(2))=1$ gives
$f(2)\in\{1,2\}$. We proceed by strong induction on $n\ge 3$ in each case.

If $f(2)=1$, then $\varphi(f(n))=f(\varphi(n))=1$ by induction.
Thus $f(n)$ is $1$ or $2$. Since $n-1\mid f(n)-1$, we get $f(n)=1$.

Suppose $f(2)=2$ and put $m=f(n)$. This time $\varphi(m)=\varphi(n)>1$,
so $m>1$ and $n-1\mid m-1$ gives $m\ge n$. For each $1\le d<n$, we have
$$
d\mid f(n)-f(n-d)=m-n+d.
$$
Hence $\gcd(m,d)=\gcd(n,d)$. In particular, every number counted by
$\varphi(n)$ is also counted by $\varphi(m)$. If $m>n$, the latter counts
$m-1$ as well, a contradiction. Thus $m=n$. $\square$
-/

namespace Bariz.Turkey.GTST2024.P2

open Nat Finset

/-- The value at zero is immaterial. Differences are taken in the integers. -/
@[expose] public def Valid (f : ℕ → ℕ) : Prop :=
  (∀ n, 0 < n → 0 < f n) ∧
  (∀ a b : ℕ, 0 < a → 0 < b → a ≠ b → (a : ℤ) - b ∣ (f a : ℤ) - f b) ∧
  ∀ a, 0 < a → f (totient a) = totient (f a)

variable {f : ℕ → ℕ}

/-- A larger integer agreeing with n modulo every positive d below n
has strictly more coprime residues. -/
lemma more_coprime {m n : ℕ} (hn : 1 < n) (lt : n < m)
    (same : ∀ d, 0 < d → d < n → n ≡ m [MOD d]) : totient n < totient m := by
  rw [totient_eq_card_coprime, totient_eq_card_coprime]
  apply Finset.card_lt_card
  have sub : {a ∈ range n | n.Coprime a} ⊆ {a ∈ range m | m.Coprime a} := by
    intro a ha
    simp only [mem_filter, mem_range] at ha ⊢
    have pos : 0 < a := by
      by_contra! h
      have := ha.2
      rw [show a = 0 by omega, coprime_zero_right] at this
      omega
    refine ⟨ha.1.trans lt, ?_⟩
    rw [coprime_iff_gcd_eq_one, ← (same a pos ha.1).gcd_eq]
    exact ha.2
  refine (ssubset_iff_of_subset sub).mpr ⟨m - 1, ?_, ?_⟩
  · exact mem_filter.mpr ⟨mem_range.mpr (by omega),
      (coprime_self_sub_right (by omega : 1 ≤ m)).mpr (by simp)⟩
  · intro h
    have := mem_range.mp (mem_filter.mp h).1
    omega

lemma classify (h : Valid f) : (∀ n, 0 < n → f n = 1) ∨ (∀ n, 0 < n → f n = n) := by
  obtain ⟨pos, div, comm⟩ := h
  have one : f 1 = 1 := by
    have eq := comm 1 (by decide)
    rw [totient_one] at eq
    have := pos 1 (by decide)
    by_contra ne
    exact (totient_lt _ (show 1 < f 1 by omega)).ne eq.symm
  have shift (n : ℕ) (hn : 1 < n) : n - 1 ∣ f n - 1 := by
    have H := div n 1 (by omega) (by decide) (by omega)
    rw [one] at H
    rwa [← Int.natCast_dvd_natCast, Int.ofNat_sub hn.le,
      Int.ofNat_sub (pos n (by omega))]
  have two := comm 2 (by decide)
  rw [totient_two, one] at two
  rcases totient_eq_one_iff.mp two.symm with h₂ | h₂
  · left
    intro n hn
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases small : n ≤ 2
      · rcases show n = 1 ∨ n = 2 by omega with rfl | rfl <;> assumption
      have eq := comm n hn
      rw [ih _ (totient_lt n (by omega)) (totient_pos.mpr hn)] at eq
      rcases totient_eq_one_iff.mp eq.symm with done | bad
      · exact done
      have d := shift n (by omega)
      rw [bad] at d
      have : n - 1 ∣ 1 := d
      exact absurd (Nat.dvd_one.mp this) (by omega)
  · right
    intro n hn
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases small : n ≤ 2
      · rcases show n = 1 ∨ n = 2 by omega with rfl | rfl <;> assumption
      have eq := comm n hn
      rw [ih _ (totient_lt n (by omega)) (totient_pos.mpr hn)] at eq
      have big : 1 < f n := by
        have := pos n hn
        by_contra! low
        rw [show f n = 1 by omega, totient_one, totient_eq_one_iff] at eq
        omega
      have lower := Nat.le_of_dvd (by omega : 0 < f n - 1) (shift n (by omega))
      by_contra ne
      apply (more_coprime (by omega : 1 < n) (by omega : n < f n) ?_).ne eq
      intro d hd dn
      have H := div n (n - d) hn (by omega) (by omega)
      rw [ih (n - d) (by omega) (by omega), Int.ofNat_sub dn.le,
        show (n : ℤ) - (n - d) = d by omega] at H
      exact modEq_iff_dvd.mpr (by
        convert dvd_sub H (dvd_refl (d : ℤ)) using 1
        omega)

public theorem solution (f : ℕ → ℕ) :
    Valid f ↔ (∀ n, 0 < n → f n = 1) ∨ (∀ n, 0 < n → f n = n) := by
  refine ⟨classify, ?_⟩
  rintro (h | h)
  · refine ⟨fun n hn => by simp [h n hn], ?_, ?_⟩
    · intro a b ha hb _
      simp [h a ha, h b hb]
    · intro a ha
      simp [h a ha, h _ (totient_pos.mpr ha)]
  · refine ⟨fun n hn => by simpa [h n hn] using hn, ?_, ?_⟩
    · intro a b ha hb _
      simp [h a ha, h b hb]
    · intro a ha
      rw [h a ha, h _ (totient_pos.mpr ha)]

end Bariz.Turkey.GTST2024.P2
