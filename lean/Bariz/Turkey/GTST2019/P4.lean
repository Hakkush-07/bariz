module

public import Mathlib.NumberTheory.Divisors
public import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic.Ring

/-!
# Turkey EGMO Team Selection Test 2019, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h2193135p16447271)

## Restatement

For a positive integer $n$, let $\sigma(n)$ be the number of positive
divisors of $n$. Let $s(n)$ count the positive divisors $a$ of $n+1$ for
which $a-1$ is a positive divisor of $n$. Find the maximum value of
$2s(n)-\sigma(n)$.

## Solution

**Answer.** $2$.

Call a divisor $d$ of $n$ good if $d+1\mid n+1$. There are $s(n)$ good
divisors. We claim that if $n=dk$ with $d,k>1$, then $d,k$ cannot both
be good. Indeed, if $d$ is good, then
$$
d+1\mid k(d+1)-(n+1)=k-1,
$$
so $d<k$. Likewise, if $k$ is good, then $k<d$.

Thus the good divisors and their complementary divisors have only $1$
and $n$ as possible common elements. Hence $2s(n)\le\sigma(n)+2$.
For $n=3$, both divisors are good, giving equality. $\square$
-/

namespace Bariz.Turkey.GTST2019.P4

open Finset

@[expose] public def good (n : ℕ) :=
  n.divisors.filter (fun d => d + 1 ∣ n + 1)

@[expose] public def score (n : ℕ) : ℤ :=
  2 * (good n).card - (n.divisors.card : ℤ)

private lemma smaller {n d k : ℕ} (h : d ∈ good n) (hk : 1 < k) (eq : k * d = n) :
    d < k := by
  have hd := (mem_filter.mp h).2
  have sub := Nat.dvd_sub (dvd_mul_left (d + 1) k) hd
  rw [mul_add, eq, mul_one, Nat.add_sub_add_left] at sub
  have := Nat.le_of_dvd (by omega) sub
  omega

private lemma upper (n : ℕ) (hn : 0 < n) : score n ≤ 2 := by
  let S := good n
  let T := S.image (fun d => n / d)
  have dvd {d : ℕ} (h : d ∈ S) : d ∣ n :=
    (Nat.mem_divisors.mp (mem_filter.mp h).1).1
  have card : T.card = S.card := by
    apply card_image_of_injOn
    intro a ha b hb eq
    exact (Nat.div_div_self (dvd ha) hn.ne').symm.trans
      ((congrArg (fun k => n / k) eq).trans (Nat.div_div_self (dvd hb) hn.ne'))
  have cover : S ∪ T ⊆ n.divisors := by
    intro d hd
    rcases mem_union.mp hd with h | h
    · exact (mem_filter.mp h).1
    · obtain ⟨k, hk, rfl⟩ := mem_image.mp h
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (dvd hk), hn.ne'⟩
  have overlap : S ∩ T ⊆ {1, n} := by
    intro d hd
    obtain ⟨h, ht⟩ := mem_inter.mp hd
    obtain ⟨k, hk, eq⟩ := mem_image.mp ht
    have prod : d * k = n := eq ▸ Nat.div_mul_cancel (dvd hk)
    rcases eq_or_lt_of_le (show 1 ≤ d from Nat.pos_of_mem_divisors (mem_filter.mp h).1)
      with e | e
    · exact mem_insert.mpr (Or.inl e.symm)
    rcases eq_or_lt_of_le (show 1 ≤ k from Nat.pos_of_mem_divisors (mem_filter.mp hk).1)
      with f | f
    · rw [← f, mul_one] at prod
      exact mem_insert.mpr (Or.inr (mem_singleton.mpr prod))
    exact (lt_asymm (smaller hk e prod) (smaller h f ((mul_comm k d).trans prod))).elim
  have un := card_le_card cover
  have inter := (card_le_card overlap).trans card_le_two
  have both := card_union_add_card_inter S T
  change 2 * (S.card : ℤ) - n.divisors.card ≤ 2
  omega

public theorem solution : IsGreatest {z | ∃ n : ℕ, 0 < n ∧ score n = z} 2 := by
  refine ⟨⟨3, by decide, ?_⟩, ?_⟩
  · unfold score good
    rw [Nat.prime_three.divisors]
    decide
  · rintro _ ⟨n, hn, rfl⟩
    exact upper n hn

end Bariz.Turkey.GTST2019.P4
