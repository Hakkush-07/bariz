module

public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.Data.Set.Card
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2023, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3041991p27390268)

## Restatement

For each integer $n>1$, let $f(n)$ be its greatest proper divisor.
Does there exist a positive integer $k$ such that $n-f(n)=k$ has
exactly $2023$ solutions?

## Solution

**Answer.** Yes. In fact we can obtain any positive number of solutions.

Write $n=pu$, where $p$ is the least prime factor of $n$. Then $f(n)=u$.
So the solutions correspond bijectively to primes $p$ such that
$$
k=(p-1)u,\qquad \gcd(u,(p-1)!)=1.
$$
Call such a prime good for $k$. Clearly $p\le k+1$.

We start with $k=1$, whose only good prime is $2$. Suppose $k+1$ is prime.
Take the least $t>1$ such that $\gcd(t,k!)=1$ and $kt+1$ is prime.
Such a $t$ exists by Dirichlet's theorem. Indeed, since $k+1$ is coprime
to $k\cdot k!$, we can take a prime larger than $k+1$ congruent to $k+1$
modulo $k\cdot k!$. It has the form $kt+1$ with $t\equiv1\pmod{k!}$.

For any prime $p\le k+1$, we have $\gcd(t,(p-1)!)=1$. Thus multiplying $k$
by $t$ affects neither divisibility by $p-1$ nor the coprimality condition
on the quotient. These good primes stay exactly the same.

Now suppose $p>k+1$ is good for $kt$, so $kt=(p-1)u$ with $u$ coprime
to $(p-1)!$. In particular $\gcd(k,u)=1$, so $p-1=ks$ for some $s>1$.
Then $t=su$, giving $\gcd(s,k!)=1$. By minimality of $t$ we have $s\ge t$,
hence $s=t$. Thus $kt+1$ is the only new good prime, and it clearly works.

Each step therefore increases the number of solutions by one, as desired.
$\square$
-/

namespace Bariz.Turkey.TST2023.P3

/-- Divide n by its least prime factor. -/
@[expose] public def f (n : ℕ) : ℕ := n / n.minFac

public theorem greatest {n : ℕ} (hn : 1 < n) :
    IsGreatest {d : ℕ | d ∣ n ∧ d < n} (f n) := by
  have pos : 0 < n := by omega
  have prime := Nat.minFac_prime hn.ne'
  constructor
  · exact ⟨Nat.div_dvd_of_dvd (Nat.minFac_dvd n), Nat.div_lt_self pos prime.one_lt⟩
  · rintro d ⟨dv, lt⟩
    obtain ⟨b, eq⟩ := dv
    have hb : 2 ≤ b := by
      by_contra! h
      have := Nat.mul_le_mul_left d (show b ≤ 1 by omega)
      omega
    rw [f, Nat.le_div_iff_mul_le prime.pos]
    have le := Nat.minFac_le_of_dvd hb (show b ∣ n from ⟨d, eq.trans (mul_comm _ _)⟩)
    exact (Nat.mul_le_mul_left d le).trans_eq eq.symm

private def good (k : ℕ) : Set ℕ :=
  {p | p.Prime ∧ ∃ u : ℕ, k = (p - 1) * u ∧ u.Coprime (p - 1).factorial}

private lemma bound {k p : ℕ} (hk : 0 < k) (h : p ∈ good k) : p ≤ k + 1 := by
  obtain ⟨_, u, e, _⟩ := h
  have := Nat.le_of_dvd hk (show p - 1 ∣ k from ⟨u, e⟩)
  omega

private lemma split {n k : ℕ} (hn : 1 < n) (h : n - f n = k) :
    k = (n.minFac - 1) * f n ∧ n.minFac ∈ good k := by
  have pr := Nat.minFac_prime hn.ne'
  have eq : n.minFac * f n = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  have key : k = (n.minFac - 1) * f n := by rw [Nat.sub_mul, eq, one_mul, h]
  refine ⟨key, pr, f n, key, ?_⟩
  by_cases one : f n = 1
  · simp [one]
  rw [Nat.coprime_factorial_iff one]
  have lt := pr.two_le
  have dvd := (Nat.minFac_dvd (f n)).trans (greatest hn).1.1
  have := Nat.minFac_le_of_dvd (Nat.minFac_prime one).two_le dvd
  omega

private lemma recover {p u : ℕ} (hp : p.Prime) (hu : u ≠ 0)
    (cop : u.Coprime (p - 1).factorial) : (p * u).minFac = p := by
  have lt := hp.two_le
  have hu' := Nat.pos_of_ne_zero hu
  have big := Nat.le_mul_of_pos_right p hu'
  have prime := Nat.minFac_prime (show p * u ≠ 1 by omega)
  apply le_antisymm (Nat.minFac_le_of_dvd lt (dvd_mul_right _ _))
  rcases prime.dvd_mul.mp (Nat.minFac_dvd (p * u)) with dv | dv
  · exact (Nat.prime_dvd_prime_iff_eq prime hp).mp dv |>.symm.le
  · have := prime.coprime_iff_not_dvd.mp (cop.of_dvd_left dv)
    rw [prime.dvd_factorial] at this
    omega

private lemma count {k : ℕ} (hk : 0 < k) :
    {n : ℕ | 1 < n ∧ n - f n = k}.ncard = (good k).ncard := by
  apply Set.ncard_congr (fun n _ => n.minFac)
  · rintro n ⟨hn, e⟩
    exact (split hn e).2
  · rintro a b ⟨ha, ea⟩ ⟨hb, eb⟩ same
    have eq := (split ha ea).1.symm.trans (split hb eb).1
    rw [same] at eq
    have := (Nat.minFac_prime hb.ne').two_le
    have ff := Nat.mul_left_cancel (by omega : 0 < b.minFac - 1) eq
    calc
      a = a.minFac * f a := (Nat.mul_div_cancel' (Nat.minFac_dvd _)).symm
      _ = b := by rw [same, ff]; exact Nat.mul_div_cancel' (Nat.minFac_dvd _)
  · rintro p ⟨hp, u, eq, cop⟩
    have nz : u ≠ 0 := by rintro rfl; simp at eq; omega
    have e := recover hp nz cop
    refine ⟨p * u, ⟨hp.one_lt.trans_le (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero nz)), ?_⟩, e⟩
    rw [f, e, Nat.mul_div_cancel_left _ hp.pos, eq, Nat.sub_mul, one_mul]

private lemma next_prime {k : ℕ} (hk : 0 < k) (hp : (k + 1).Prime) :
    ∃ t : ℕ, 1 < t ∧ t.Coprime k.factorial ∧ (k * t + 1).Prime := by
  have cop : (k + 1).Coprime (k * k.factorial) := by
    rw [Nat.coprime_mul_iff_right]
    exact ⟨hp.coprime_iff_not_dvd.mpr (fun h => (Nat.le_of_dvd hk h).not_gt (by omega)),
      hp.coprime_factorial_of_lt (by omega)⟩
  have pos := Nat.mul_pos hk (Nat.factorial_pos k)
  obtain ⟨p, big, prime, mod⟩ := Nat.forall_exists_prime_gt_and_modEq (k + 1) pos.ne' cop
  obtain ⟨v, e⟩ := (Nat.modEq_iff_dvd' big.le).mp mod.symm
  have eq : k * (v * k.factorial + 1) + 1 = p := by
    have := Nat.sub_add_cancel big.le
    rw [e] at this
    linarith
  refine ⟨v * k.factorial + 1, ?_, ?_, eq.symm ▸ prime⟩
  · apply Nat.lt_of_mul_lt_mul_left (a := k)
    omega
  · rw [Nat.coprime_mul_right_add_left]; simp

private lemma small {k t p : ℕ} (cop : t.Coprime k.factorial) (le : p ≤ k + 1) :
    p ∈ good (k * t) ↔ p ∈ good k := by
  have lt : p - 1 ≤ k := by omega
  constructor
  · rintro ⟨hp, u, eq, hu⟩
    have pos := Nat.sub_pos_of_lt hp.one_lt
    have dvd : p - 1 ∣ k * t := ⟨u, eq⟩
    obtain ⟨v, ev⟩ :=
      (cop.of_dvd_right (Nat.dvd_factorial pos lt)).symm.dvd_of_dvd_mul_right dvd
    rw [ev, mul_assoc] at eq
    have := Nat.mul_left_cancel pos eq
    rw [← this] at hu
    exact ⟨hp, v, ev, hu.of_dvd_left (dvd_mul_right _ _)⟩
  · rintro ⟨hp, u, eq, hu⟩
    refine ⟨hp, u * t, by rw [eq, mul_assoc], ?_⟩
    exact hu.mul_left (cop.of_dvd_right (Nat.factorial_dvd_factorial lt))

private lemma enlarge {k : ℕ} (hk : 0 < k) (hp : (k + 1).Prime) :
    ∃ l : ℕ, 0 < l ∧ (l + 1).Prime ∧ (good l).ncard = (good k).ncard + 1 := by
  classical
  let H := next_prime hk hp
  let t := Nat.find H
  obtain ⟨gt, cop, pr⟩ := Nat.find_spec H
  have big : k < k * t := lt_mul_of_one_lt_right hk gt
  have eq : good (k * t) = insert (k * t + 1) (good k) := by
    ext p
    rw [Set.mem_insert_iff]
    constructor
    · intro goodp
      by_cases le : p ≤ k + 1
      · exact Or.inr ((small cop le).mp goodp)
      left
      obtain ⟨prime, u, eq, hu⟩ := goodp
      have dvd : k ∣ (p - 1) * u := eq ▸ dvd_mul_right k t
      obtain ⟨s, es⟩ :=
        (hu.of_dvd_right (Nat.dvd_factorial hk (by omega))).symm.dvd_of_dvd_mul_right dvd
      rw [es, mul_assoc] at eq
      have hs := Nat.mul_left_cancel hk eq
      have ds : s ∣ t := ⟨u, hs⟩
      have lt : 1 < s := by
        apply Nat.lt_of_mul_lt_mul_left (a := k)
        omega
      have ps : (k * s + 1).Prime := by rwa [show k * s + 1 = p by omega]
      have ts : t ≤ s := Nat.find_min' H ⟨lt, cop.of_dvd_left ds, ps⟩
      have st : s ≤ t := Nat.le_of_dvd (Nat.zero_lt_of_lt gt) ds
      rw [le_antisymm st ts] at es
      omega
    · rintro (rfl | h)
      · exact ⟨pr, 1, by simp, by simp⟩
      · exact (small cop (bound hk h)).mpr h
  refine ⟨k * t, hk.trans big, pr, ?_⟩
  have fin : (good k).Finite := (Set.finite_Iic _).subset fun _ h => bound hk h
  have new : k * t + 1 ∉ good k := by
    intro h
    have := bound hk h
    omega
  rw [eq, Set.ncard_insert_of_notMem new fin]

public theorem prescribed (r : ℕ) :
    ∃ k : ℕ, 0 < k ∧ (k + 1).Prime ∧ {n : ℕ | 1 < n ∧ n - f n = k}.ncard = r + 1 := by
  induction r with
  | zero =>
    have eq : good 1 = {2} := by
      ext p
      constructor
      · intro h
        exact le_antisymm (bound Nat.one_pos h) h.1.two_le
      · rintro (rfl : p = 2)
        exact ⟨Nat.prime_two, 1, by decide, by simp⟩
    exact ⟨1, Nat.one_pos, Nat.prime_two, by rw [count Nat.one_pos, eq, Set.ncard_singleton]⟩
  | succ r ih =>
    obtain ⟨k, hk, hp, h⟩ := ih
    obtain ⟨l, hl, prime, e⟩ := enlarge hk hp
    rw [count hk] at h
    exact ⟨l, hl, prime, by rw [count hl, e, h]⟩

public theorem solution :
    ∃ k : ℕ, 0 < k ∧ {n : ℕ | 1 < n ∧ n - f n = k}.ncard = 2023 := by
  obtain ⟨k, hk, _, c⟩ := prescribed 2022
  exact ⟨k, hk, c⟩

end Bariz.Turkey.TST2023.P3
