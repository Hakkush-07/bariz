module

public import Mathlib.Data.Set.Function
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.IntervalCases

/-!
# Turkey EGMO Team Selection Test 2018, Problem 6

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1588907p9840674)

## Restatement

Let $f$ be a bijection from the positive integers to themselves. Prove that
$$
f(mn)=f(m)f(n)
$$
for all positive integers $m,n$ if and only if
$$
f(\operatorname{lcm}(m,n))=\operatorname{lcm}(f(m),f(n))
$$
for all positive integers $m,n$.

## Solution

If $f$ preserves products, then
$$
x\mid y\iff f(x)\mid f(y),
$$
since we may write any quotient $f(y)/f(x)$ that is an integer as $f(z)$
and use injectivity. Thus $f$ takes common multiples to common multiples
and preserves the least one under divisibility.

Conversely, suppose $f$ preserves least common multiples. We again have
the displayed equivalence, since $x\mid y$ means $\operatorname{lcm}(x,y)=y$.
It follows that $f(1)=1$ and that coprime numbers have coprime images.
Hence $f$ preserves products of coprime numbers.

Fix a prime $p$. We prove $f(pn)=f(p)f(n)$ by induction on $n$.
The case $p\nmid n$ is settled. Otherwise write $n=pm$ and let
$f(pn)=qf(n)$. Then
$$
f(m)\mid qf(m)\mid f(pn).
$$
Both divisibilities are strict, since $q>1$ and $f(m)\ne f(n)$.
But $n$ is the only integer strictly between $m$ and $p^2m$ under
divisibility. Thus $qf(m)=f(n)=f(p)f(m)$ by induction, so $q=f(p)$.
Applying this identity to each prime factor gives the result. $\square$
-/

namespace Bariz.Turkey.GTST2018.P6

private def Transports (f : ℕ → ℕ) : Prop :=
  ∀ {x y}, 0 < x → 0 < y → (f x ∣ f y ↔ x ∣ y)

variable {f : ℕ → ℕ} (hf : Set.BijOn f (Set.Ioi 0) (Set.Ioi 0))

private lemma interval {p m x : ℕ} (hp : p.Prime) (hm : 0 < m)
    (a : m ∣ x) (b : x ∣ p * (p * m)) : x = m ∨ x = p * m ∨ x = p * (p * m) := by
  obtain ⟨u, rfl⟩ := a
  rw [← mul_assoc, mul_comm _ m, Nat.mul_dvd_mul_iff_left hm, ← sq] at b
  obtain ⟨k, hk, rfl⟩ := (Nat.dvd_prime_pow hp).mp b
  interval_cases k <;> simp [sq, mul_comm, mul_left_comm]

private lemma larger {p m : ℕ} (hp : p.Prime) (hm : 0 < m) : m < p * m := by
  simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hm

include hf

private lemma mapsOne (h : Transports f) : f 1 = 1 := by
  obtain ⟨n, hn, hn'⟩ := hf.surjOn (show 1 ∈ Set.Ioi (0 : ℕ) from Nat.one_pos)
  exact Nat.eq_one_of_dvd_one (hn' ▸ (h Nat.one_pos hn).mpr (one_dvd n))

private lemma coprime (h : Transports f) {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hc : x.Coprime y) : (f x).Coprime (f y) := by
  obtain ⟨d, hd, e⟩ := hf.surjOn
    (Set.mem_Ioi.mpr (Nat.gcd_pos_of_pos_left (f y) (hf.mapsTo hx)))
  have a : d ∣ x := (h hd hx).mp (e.symm ▸ Nat.gcd_dvd_left _ _)
  have b : d ∣ y := (h hd hy).mp (e.symm ▸ Nat.gcd_dvd_right _ _)
  have d1 : d = 1 := Nat.eq_one_of_dvd_one (by rw [← hc.gcd_eq_one]; exact Nat.dvd_gcd a b)
  exact e.symm.trans (by rw [d1, mapsOne hf h])

private lemma primeStep (h : Transports f)
    (lcm : ∀ x y, 0 < x → 0 < y → f (Nat.lcm x y) = Nat.lcm (f x) (f y))
    {p : ℕ} (hp : p.Prime) (n : ℕ) (hn : 0 < n) : f (p * n) = f p * f n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hd : p ∣ n
    · obtain ⟨m, rfl⟩ := hd
      have hm := Nat.pos_of_mul_pos_left hn
      have hpn := Nat.mul_pos hp.pos hn
      obtain ⟨q, eq⟩ := (h hn hpn).mpr (dvd_mul_left _ _)
      have hq := Nat.pos_of_mul_pos_left (eq ▸ (show 0 < f (p * (p * m)) from hf.mapsTo hpn))
      obtain ⟨x, hx, ex⟩ := hf.surjOn (Set.mem_Ioi.mpr (Nat.mul_pos (hf.mapsTo hm) hq))
      have a : m ∣ x := (h hm hx).mp (by rw [ex]; exact dvd_mul_right _ _)
      have b : x ∣ p * (p * m) := (h hx hpn).mp (by
        rw [ex, eq]
        exact Nat.mul_dvd_mul_right ((h hm hn).mpr (dvd_mul_left _ _)) q)
      have mid : x = p * m := by
        rcases interval hp hm a b with rfl | e | rfl
        · have q1 : q = 1 := Nat.mul_left_cancel (hf.mapsTo hm)
            (ex.symm.trans (mul_one _).symm)
          rw [q1, mul_one] at eq
          exact ((larger hp hn).ne' (hf.injOn hpn hn eq)).elim
        · exact e
        · exact ((larger hp hm).ne' (hf.injOn hn hm
            (Nat.mul_right_cancel hq (eq.symm.trans ex)))).elim
      rw [mid, ih m (larger hp hm) hm, mul_comm (f p)] at ex
      have qp := Nat.mul_left_cancel (hf.mapsTo hm) ex
      rw [eq, ← qp, mul_comm]
    · have hc := hp.coprime_iff_not_dvd.mpr hd
      rw [← hc.lcm_eq_mul, lcm _ _ hp.pos hn, (coprime hf h hp.pos hn hc).lcm_eq_mul]

public theorem solution :
    (∀ m n, 0 < m → 0 < n → f (m * n) = f m * f n) ↔
      (∀ m n, 0 < m → 0 < n → f (Nat.lcm m n) = Nat.lcm (f m) (f n)) := by
  constructor
  · intro mul
    have h : Transports f := by
      intro x y hx hy
      constructor
      · rintro ⟨q, eq⟩
        have hq := Nat.pos_of_mul_pos_left (eq ▸ (show 0 < f y from hf.mapsTo hy))
        obtain ⟨z, hz, rfl⟩ := hf.surjOn (Set.mem_Ioi.mpr hq)
        exact ⟨z, hf.injOn hy (Nat.mul_pos hx hz) (eq.trans (mul x z hx hz).symm)⟩
      · rintro ⟨z, rfl⟩
        exact ⟨f z, mul x z hx (Nat.pos_of_mul_pos_left hy)⟩
    intro m n hm hn
    have hl := Nat.lcm_pos hm hn
    apply Nat.dvd_antisymm
    · obtain ⟨z, hz, e⟩ := hf.surjOn (Set.mem_Ioi.mpr (Nat.lcm_pos (hf.mapsTo hm) (hf.mapsTo hn)))
      rw [← e]
      exact (h hl hz).mpr (Nat.lcm_dvd
        ((h hm hz).mp (by rw [e]; exact Nat.dvd_lcm_left _ _))
        ((h hn hz).mp (by rw [e]; exact Nat.dvd_lcm_right _ _)))
    · exact Nat.lcm_dvd ((h hm hl).mpr (Nat.dvd_lcm_left _ _))
        ((h hn hl).mpr (Nat.dvd_lcm_right _ _))
  · intro lcm
    have h : Transports f := by
      intro x y hx hy
      have eq := lcm x y hx hy
      constructor
      · intro hd
        have e := hf.injOn (Nat.lcm_pos hx hy) hy (eq.trans (Nat.lcm_eq_right hd))
        exact e ▸ Nat.dvd_lcm_left x y
      · intro hd
        rw [Nat.lcm_eq_right hd] at eq
        exact eq.symm ▸ Nat.dvd_lcm_left (f x) (f y)
    intro m n hm hn
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      by_cases one : m = 1
      · simp [one, mapsOne hf h]
      obtain ⟨p, hp, t, rfl⟩ := Nat.exists_prime_and_dvd one
      have ht := Nat.pos_of_mul_pos_left hm
      rw [mul_assoc, primeStep hf h lcm hp _ (Nat.mul_pos ht hn), ih t (larger hp ht) ht,
        primeStep hf h lcm hp _ ht, mul_assoc]

end Bariz.Turkey.GTST2018.P6
