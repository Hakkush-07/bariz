module

public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Turkey Team Selection Test 2011, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h419811p2370442)

## Restatement

Determine all functions $f:\mathbb Q_{>0}\to\mathbb Q_{>0}$ such that
$$
f\left(\frac{x}{x+1}\right)=\frac{f(x)}{x+1},
\qquad f\left(\frac1x\right)=\frac{f(x)}{x^3}
$$
for all positive rational numbers $x$.

## Solution

**Answer.** For any positive rational constant $c$,
$$
f(m/n)=c\,\frac{m^2}{n}\qquad\text{when }\gcd(m,n)=1.
$$

Put $c=f(1)$. Applying the first equation to $1/x$ and using the second
gives
$$
f(x+1)=\frac{(x+1)^2}{x^2}f(x).
$$
Hence the proposed formula, true for $1$, is preserved both by adding $1$
and by taking reciprocals. Every positive rational can be reached this way.
Indeed, subtract the smaller of its numerator and denominator from the
larger until the two agree. Coprimality is preserved, so we end at $1/1$,
and the operations can be reversed using the two transformations above.

Conversely, if $x=m/n$ is reduced then $m/(m+n)$ and $n/m$ are also
reduced. Substitution verifies the equations. $\square$
-/

namespace Bariz.Turkey.TST2011.P1

private lemma euclid (P : ℕ → ℕ → Prop) (base : P 1 1)
    (flip : ∀ m n, 0 < m → 0 < n → P m n → P n m)
    (step : ∀ m n, 0 < m → 0 < n → P m n → P (m + n) n)
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (co : Nat.Coprime m n) : P m n := by
  induction h : m + n using Nat.strong_induction_on generalizing m n with
  | ind k ih =>
    rcases lt_trichotomy m n with lt | eq | gt
    · have a := ih (n - m + m) (by omega) _ _ (by omega) hm
        ((Nat.coprime_sub_self_left lt.le).mpr co.symm) rfl
      have b := step _ _ (by omega) hm a
      rw [Nat.sub_add_cancel lt.le] at b
      exact flip _ _ hn hm b
    · subst m
      rw [Nat.coprime_self] at co
      simpa only [co] using base
    · have a := ih (m - n + n) (by omega) _ _ (by omega) hn
        ((Nat.coprime_sub_self_left gt.le).mpr co) rfl
      have b := step _ _ (by omega) hn a
      rwa [Nat.sub_add_cancel gt.le] at b

private lemma reduced {x : ℚ} (hx : 0 < x) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ Nat.Coprime m n ∧ x = (m : ℚ) / n := by
  have pos := Rat.num_pos.mpr hx
  refine ⟨x.num.natAbs, x.den, by omega, x.den_pos, x.reduced, ?_⟩
  have eq : (x.num.natAbs : ℚ) = (x.num : ℚ) := by
    rw [← Int.cast_natCast, show (x.num.natAbs : ℤ) = x.num by omega]
  rw [eq, Rat.num_div_den]

private lemma components {m n : ℕ} (hn : 0 < n) (co : Nat.Coprime m n) :
    ((m : ℚ) / n).num = (m : ℤ) ∧ (((m : ℚ) / n).den : ℤ) = n := by
  have pos : 0 < (n : ℤ) := by exact_mod_cast hn
  have cop : Nat.Coprime (m : ℤ).natAbs (n : ℤ).natAbs := co
  simpa using And.intro (Rat.num_div_eq_of_coprime pos cop) (Rat.den_div_eq_of_coprime pos cop)

@[expose] public def Good (f : ℚ → ℚ) :=
  ∀ x : ℚ, 0 < x → 0 < f x ∧ f (x / (x + 1)) = f x / (x + 1) ∧ f (1 / x) = f x / x ^ 3

@[expose] public def Formula (f : ℚ → ℚ) (c : ℚ) :=
  ∀ m n : ℕ, 0 < m → 0 < n → Nat.Coprime m n → f (m / (n : ℚ)) = c * m ^ 2 / n

private lemma add_one {f : ℚ → ℚ} (hf : Good f) {x : ℚ} (hx : 0 < x) :
    f (x + 1) = (x + 1) ^ 2 / x ^ 2 * f x := by
  have h := (hf (1 / x) (by positivity)).2.1
  rw [show 1 / x / (1 / x + 1) = 1 / (x + 1) by field_simp; ring,
    (hf (x + 1) (by positivity)).2.2, (hf x hx).2.2] at h
  rw [div_eq_iff (by positivity)] at h
  rw [h]
  field_simp
  ring

public theorem solution (f : ℚ → ℚ) : Good f ↔ ∃ c : ℚ, 0 < c ∧ Formula f c := by
  constructor
  · intro hf
    refine ⟨f 1, (hf 1 one_pos).1, ?_⟩
    apply euclid
    · simp
    · intro m n hm hn h
      rw [show (n : ℚ) / m = 1 / ((m : ℚ) / n) by field_simp,
        (hf (m / (n : ℚ)) (by positivity)).2.2, h]
      field_simp
    · intro m n hm hn h
      rw [Nat.cast_add, show ((m : ℚ) + n) / n = m / (n : ℚ) + 1 by field_simp,
        add_one hf (x := m / (n : ℚ)) (by positivity), h]
      field_simp
  · rintro ⟨c, hc, form⟩ x hx
    obtain ⟨m, n, hm, hn, co, rfl⟩ := reduced hx
    have co' : Nat.Coprime m (m + n) := Nat.coprime_self_add_right.mpr co
    rw [show (m : ℚ) / n / (m / (n : ℚ) + 1) = m / ((m + n : ℕ) : ℚ) by
          push_cast; field_simp,
      show 1 / ((m : ℚ) / n) = n / (m : ℚ) by field_simp,
      form m n hm hn co, form n m hn hm co.symm, form m _ hm (by omega) co', Nat.cast_add]
    exact ⟨by positivity, by field_simp, by field_simp⟩

public theorem examples (c : ℚ) (hc : 0 < c) :
    Good (fun x => c * x.num ^ 2 / (x.den : ℚ)) := by
  refine (solution _).mpr ⟨c, hc, ?_⟩
  intro m n _ hn co
  obtain ⟨a, b⟩ := components hn co
  have e : ((m : ℚ) / n).den = n := by omega
  simp [a, e]

end Bariz.Turkey.TST2011.P1
