module

public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Turkey Junior Mathematical Olympiad 2019, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1974290p13695122)

## Restatement

Find all triples $(a,p,n)$ of positive integers with $p$ prime such that
$2a^2+3a-44=3p^n$.

## Solution

Write $x=a-4$. Our equation becomes
$$
x(2x+19)=3p^n,
$$
so $x>0$. If either factor is coprime to $p$, that factor divides $3$.
Since $2x+19>3$, we get $x=1$ or $3$, giving $p^n=7$ or $25$,
respectively.

Otherwise $p$ divides both factors, so $p\mid19$ and $p=19$.
Write $x=19u$. Then
$$
19^2u(2u+1)=3\cdot19^n.
$$
At least one of $u,2u+1$ is coprime to $19$, so again one of them
divides $3$. Thus $u=1$ or $3$. The latter gives a factor $7$ on the
left and is impossible. Hence $x=19$ and $n=2$.

The solutions $(a,p,n)$ are $(5,7,1),(7,5,2),(23,19,2)$, and each
works by substitution. $\square$
-/

namespace Bariz.Turkey.JMO2019.P1

variable {a p n : ℕ}

private lemma factors (hp : p.Prime) {x y : ℕ}
    (hx : x ∣ 3 * p ^ n) (hy : y ∣ 3 * p ^ n) (big : 2 * x < y) :
    x = 1 ∨ x = 3 ∨ (p ∣ x ∧ p ∣ y) := by
  have small {t : ℕ} (ht : t ∣ 3 * p ^ n) (ne : ¬ p ∣ t) : t = 1 ∨ t = 3 := by
    have h := (hp.coprime_iff_not_dvd.mpr ne).symm
    exact (Nat.dvd_prime Nat.prime_three).mp ((h.pow_right n).dvd_of_dvd_mul_right ht)
  by_cases px : p ∣ x
  · by_cases py : p ∣ y
    · exact Or.inr (Or.inr ⟨px, py⟩)
    · have := small hy py
      have pos := Nat.pos_of_dvd_of_pos hx (Nat.mul_pos (by decide) (pow_pos hp.pos _))
      omega
  · have := small hx px
    tauto

private lemma factor_cases (hp : p.Prime) {x : ℕ} (eq : x * (2 * x + 19) = 3 * p ^ n) :
    x = 1 ∨ x = 3 ∨ x = 19 := by
  have hx : x ∣ 3 * p ^ n := ⟨_, eq.symm⟩
  have hy : 2 * x + 19 ∣ 3 * p ^ n := eq ▸ dvd_mul_left _ _
  rcases factors hp hx hy (by omega) with h | h | ⟨px, py⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  have pd : p ∣ 19 := (Nat.dvd_add_right (dvd_mul_of_dvd_right px 2)).mp py
  have prime := ((Nat.dvd_prime (by norm_num : Nat.Prime 19)).mp pd).resolve_left hp.ne_one
  subst p
  obtain ⟨u, rfl⟩ := px
  have hu : u ∣ 3 * 19 ^ n := dvd_trans (dvd_mul_left u 19) hx
  have hv : 2 * u + 1 ∣ 3 * 19 ^ n := by
    apply dvd_trans _ hy
    exact ⟨19, by ring⟩
  rcases factors hp hu hv (by omega) with h | h | ⟨pu, pv⟩
  · omega
  · subst u
    have d : 7 ∣ 19 ^ n := by omega
    exact (show ¬ 7 ∣ 19 by decide) ((by norm_num : Nat.Prime 7).dvd_of_dvd_pow d) |>.elim
  · omega

private lemma powers (hp : p.Prime) (hn : 0 < n) {q k : ℕ}
    (hq : q.Prime) (eq : p ^ n = q ^ k) : p = q ∧ n = k := by
  have d : p ∣ q ^ k := eq ▸ dvd_pow_self p hn.ne'
  have same := ((Nat.dvd_prime hq).mp (hp.dvd_of_dvd_pow d)).resolve_left hp.ne_one
  subst q
  exact ⟨rfl, (Nat.pow_right_inj hp.one_lt).mp eq⟩

public theorem solution (ha : 0 < a) (hp : p.Prime) (hn : 0 < n) :
    2 * a ^ 2 + 3 * a = 44 + 3 * p ^ n ↔
      (a = 5 ∧ p = 7 ∧ n = 1) ∨ (a = 7 ∧ p = 5 ∧ n = 2) ∨ (a = 23 ∧ p = 19 ∧ n = 2) := by
  constructor
  · intro h
    have lo : 4 ≤ a := by
      by_contra! small
      interval_cases a <;> norm_num at h <;> omega
    have eq : (a - 4) * (2 * (a - 4) + 19) = 3 * p ^ n := by
      have e : a - 4 + 4 = a := Nat.sub_add_cancel lo
      rw [← e] at h
      nlinarith
    rcases factor_cases hp eq with e | e | e
    · have av : a = 5 := by omega
      subst a
      exact Or.inl ⟨rfl, powers hp hn (by norm_num) (by norm_num at h ⊢; omega)⟩
    · have av : a = 7 := by omega
      subst a
      exact Or.inr (Or.inl ⟨rfl, powers hp hn (by norm_num) (by norm_num at h ⊢; omega)⟩)
    · have av : a = 23 := by omega
      subst a
      exact Or.inr (Or.inr ⟨rfl, powers hp hn (by norm_num) (by norm_num at h ⊢; omega)⟩)
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> decide

end Bariz.Turkey.JMO2019.P1
