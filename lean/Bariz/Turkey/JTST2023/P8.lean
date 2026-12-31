module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Set.Card
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Turkey JBMO Team Selection Test 2023, Problem 8

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3063107p27627659)

## Restatement

Can there be a prime $p$ for which exactly $777$ positive integers $n$ make
$$
\frac{n^3+np+1}{n+p+1}
$$
an integer?

## Solution

**Answer.** No.

Writing $d=n+p+1$ and reducing the numerator modulo $d$ gives
$$
n^3+np+1\equiv -(p+1)^3-p(p+1)+1=-p(p+2)^2\pmod d.
$$
So we are counting divisors $d$ of $p(p+2)^2$ with $d\ge p+2$.
If $p=2$ there are at most $32$ such divisors. Otherwise $p$ is coprime
to $p+2$. Write $N$ for the number of divisors of $(p+2)^2$.

The divisors divisible by $p$ are of the form $pe$ with $e\mid(p+2)^2$.
All but $p$ itself qualify, since $2p\ge p+2$. This gives $N-1$ choices.
The remaining divisors are precisely those of $(p+2)^2$. Pairing each
with its complementary divisor, we get one above $p+2$ and one below
in each pair, except that $p+2$ is paired with itself. Thus $(N+1)/2$
of these qualify.

Altogether we have $(3N-1)/2$ choices. This cannot be $777$, since
$2\cdot777+1$ is not divisible by $3$. $\square$
-/

namespace Bariz.Turkey.JTST2023.P8

open Finset

private lemma reduce (n p : ℕ) :
    n + p + 1 ∣ n ^ 3 + n * p + 1 ↔ n + p + 1 ∣ p * (p + 2) ^ 2 := by
  have dv : n + p + 1 ∣ n ^ 3 + n * p + 1 + p * (p + 2) ^ 2 := by
    rw [Nat.dvd_add_iff_left (Nat.dvd_mul_right (n + p + 1) (n * (p + 1)))]
    exact ⟨n ^ 2 + (p + 1) ^ 2 + p, by ring⟩
  exact ⟨fun h => (Nat.dvd_add_iff_right h).mpr dv,
    fun h => (Nat.dvd_add_iff_left h).mpr dv⟩

private def large (m a : ℕ) : Finset ℕ := {d ∈ m.divisors | a ≤ d}

private lemma count {p : ℕ} (hp : p.Prime) :
    {n : ℕ | 0 < n ∧ n + p + 1 ∣ n ^ 3 + n * p + 1}.ncard =
      (large (p * (p + 2) ^ 2) (p + 2)).card := by
  have nz : p * (p + 2) ^ 2 ≠ 0 := mul_ne_zero hp.ne_zero (pow_ne_zero _ (by omega))
  rw [← Set.ncard_coe_finset]
  apply Set.ncard_congr (fun n _ => n + p + 1)
  · rintro n ⟨hn, dv⟩
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨(reduce n p).mp dv, nz⟩, by omega⟩
  · intros
    omega
  · intro d hd
    obtain ⟨dm, le⟩ := mem_filter.mp hd
    have e : d - (p + 1) + p + 1 = d := by omega
    refine ⟨d - (p + 1), ⟨by omega, (reduce _ _).mpr ?_⟩, e⟩
    rw [e]
    exact (Nat.mem_divisors.mp dm).1

/-- Complementary divisors exchange the two sides of the square root. -/
private lemma half {a : ℕ} (ha : 0 < a) :
    2 * (large (a ^ 2) a).card = (a ^ 2).divisors.card + 1 := by
  let s := (a ^ 2).divisors
  have nz : a ^ 2 ≠ 0 := pow_ne_zero _ ha.ne'
  have root : a ∈ s := Nat.mem_divisors.mpr ⟨by rw [sq]; exact dvd_mul_right _ _, nz⟩
  have rev (d : ℕ) (hd : d ∈ s) : a ^ 2 / d ∈ s ∧ a ^ 2 / (a ^ 2 / d) = d := by
    have dv := (Nat.mem_divisors.mp hd).1
    exact ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd dv, nz⟩, Nat.div_div_self dv nz⟩
  have lt (d : ℕ) (hd : d ∈ s) : a ^ 2 / d < a ↔ a < d := by
    have pos := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (Nat.pos_of_ne_zero nz)
    rw [Nat.div_lt_iff_lt_mul pos, sq, Nat.mul_lt_mul_left ha]
  have pair : ((s.filter (a ≤ ·)).erase a).card = (s.filter (fun d => ¬a ≤ d)).card := by
    refine card_bij' (fun d _ => a ^ 2 / d) (fun d _ => a ^ 2 / d) ?_ ?_ ?_ ?_
    · intro d hd
      obtain ⟨ne, dm⟩ := mem_erase.mp hd
      obtain ⟨dv, le⟩ := mem_filter.mp dm
      exact mem_filter.mpr ⟨(rev d dv).1, not_le.mpr ((lt d dv).mpr (by omega))⟩
    · intro d hd
      obtain ⟨dv, nd⟩ := mem_filter.mp hd
      obtain ⟨dm, e⟩ := rev d dv
      have big := (lt _ dm).mp (by rw [e]; omega)
      exact mem_erase.mpr ⟨big.ne', mem_filter.mpr ⟨dm, big.le⟩⟩
    · exact fun d hd => (rev d (mem_filter.mp (mem_erase.mp hd).2).1).2
    · exact fun d hd => (rev d (mem_filter.mp hd).1).2
  have root' : a ∈ s.filter (a ≤ ·) := mem_filter.mpr ⟨root, le_rfl⟩
  have := card_erase_add_one root'
  have := card_filter_add_card_filter_not (s := s) (a ≤ ·)
  change 2 * (s.filter (a ≤ ·)).card = s.card + 1
  omega

private lemma separate {p : ℕ} (hp : p.Prime) (ht : 2 < p) :
    (large (p * (p + 2) ^ 2) (p + 2)).card =
      (large ((p + 2) ^ 2) (p + 2)).card + (((p + 2) ^ 2).divisors.card - 1) := by
  let m := (p + 2) ^ 2
  let s := m.divisors.erase 1
  have nz : m ≠ 0 := pow_ne_zero _ (by omega)
  have no : ¬p ∣ m := by
    intro h
    have dv := (Nat.dvd_add_iff_right (dvd_refl p)).mpr (hp.dvd_of_dvd_pow h)
    exact ht.not_ge (Nat.le_of_dvd (by decide) dv)
  have split : large (p * m) (p + 2) = large m (p + 2) ∪ s.image (p * ·) := by
    ext d
    rw [mem_union, mem_image]
    constructor
    · intro hd
      obtain ⟨dm, le⟩ := mem_filter.mp hd
      have dv := (Nat.mem_divisors.mp dm).1
      by_cases pd : p ∣ d
      · right
        obtain ⟨e, rfl⟩ := pd
        refine ⟨e, mem_erase.mpr ⟨?_, Nat.mem_divisors.mpr
          ⟨(Nat.mul_dvd_mul_iff_left hp.pos).mp dv, nz⟩⟩, rfl⟩
        rintro rfl
        omega
      · have cop := (hp.coprime_iff_not_dvd.mpr pd).symm
        left
        exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨cop.dvd_of_dvd_mul_left dv, nz⟩, le⟩
    · intro h
      refine mem_filter.mpr ?_
      rw [Nat.mem_divisors]
      have nonzero := mul_ne_zero hp.ne_zero nz
      rcases h with h | ⟨e, he, rfl⟩
      · obtain ⟨dm, le⟩ := mem_filter.mp h
        exact ⟨⟨(Nat.mem_divisors.mp dm).1.trans (dvd_mul_left m p), nonzero⟩, le⟩
      · obtain ⟨ne, dm⟩ := mem_erase.mp he
        have dv := (Nat.mem_divisors.mp dm).1
        have pos := Nat.pos_of_dvd_of_pos dv (Nat.pos_of_ne_zero nz)
        have := Nat.mul_le_mul_left p (show 2 ≤ e by omega)
        exact ⟨⟨(Nat.mul_dvd_mul_iff_left hp.pos).mpr dv, nonzero⟩, by omega⟩
  have dis : Disjoint (large m (p + 2)) (s.image (p * ·)) := by
    rw [disjoint_left]
    intro d h₁ h₂
    obtain ⟨e, _, rfl⟩ := mem_image.mp h₂
    exact no ((dvd_mul_right p e).trans (Nat.mem_divisors.mp (mem_filter.mp h₁).1).1)
  have inj : Function.Injective (p * ·) := fun _ _ e => Nat.mul_left_cancel hp.pos e
  rw [split, card_union_of_disjoint dis, card_image_of_injective _ inj]
  exact congrArg (_ + ·) (card_erase_of_mem (Nat.one_mem_divisors.mpr nz))

public theorem solution {p : ℕ} (hp : p.Prime) :
    {n : ℕ | 0 < n ∧ n + p + 1 ∣ n ^ 3 + n * p + 1}.ncard ≠ 777 := by
  rw [count hp]
  rcases hp.two_le.eq_or_lt with rfl | ht
  · decide +kernel
  rw [separate hp ht]
  have := half (show 0 < p + 2 by omega)
  omega

end Bariz.Turkey.JTST2023.P8
