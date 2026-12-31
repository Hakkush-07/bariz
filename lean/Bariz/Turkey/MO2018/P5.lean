module

public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto

/-!
# Turkey Mathematical Olympiad 2018, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h1747662p11382466)

## Restatement

Suppose that four positive integers $a_1,a_2,a_3,a_4$ cannot be arranged
around a circle with every two neighbors relatively prime. Find the largest
possible number of ordered triples $(i,j,k)$ of distinct indices for which
$$
\gcd(a_i,a_j)^2\mid a_k.
$$

## Solution

**Answer.** $16$, attained by $1,2,3,6$. Indeed, $6$ has only one possible
neighbor, and exactly four of the six pairs are coprime. Each of these four
pairs gives four triples, and the other pairs give none.

For the upper bound, count $(i,j,k)$ and $(j,i,k)$ only once. Each choice
of three indices gives at most three triples. If each gives at most two,
then we are done.

Suppose therefore that $a,b,c$ give all three triples. We claim that
they are pairwise coprime. Indeed, $g=\gcd(a,b)$ satisfies $g^2\mid c$,
so $g$ divides all three numbers. Hence
$$
g^2\mid\gcd(b,c)^2\mid a,\qquad g^2\mid\gcd(c,a)^2\mid b.
$$
Thus $g^2\mid g$, so $g=1$. The other pairs are similar.

The remaining number $d$ is coprime to at most one of $a,b,c$, since
otherwise we could insert $d$ between two of them on the circle. For
each noncoprime pair involving $d$, its gcd cannot divide either of the
remaining two numbers, by the pairwise coprimality of $a,b,c$. Thus at
most four pairs contribute, each at most twice. This gives at most eight
triples before restoring the order of the first two indices. $\square$
-/

namespace Bariz.Turkey.MO2018.P5

/-- The three circular orders up to rotation and reversal. -/
@[expose] public def Circle (a b c d : ℕ) : Prop :=
  (a.gcd b = 1 ∧ b.gcd c = 1 ∧ c.gcd d = 1 ∧ a.gcd d = 1) ∨
  (a.gcd b = 1 ∧ b.gcd d = 1 ∧ c.gcd d = 1 ∧ a.gcd c = 1) ∨
  (a.gcd c = 1 ∧ b.gcd c = 1 ∧ b.gcd d = 1 ∧ a.gcd d = 1)

@[expose] public def good (a b c : ℕ) := if a.gcd b ^ 2 ∣ c then 1 else 0

/-- For three fixed indices, choose which one goes last. -/
@[expose] public def score (a b c : ℕ) := good a b c + good b c a + good c a b

/-- Each choice counted by score gives two ordered triples of indices. -/
@[expose] public def count (a b c d : ℕ) :=
  2 * (score a b c + score a b d + score a c d + score b c d)

variable {a b c d : ℕ}

private lemma coprime (ha : 0 < a) (h : 3 ≤ score a b c) : a.gcd b = 1 := by
  have full : a.gcd b ^ 2 ∣ c ∧ b.gcd c ^ 2 ∣ a ∧ c.gcd a ^ 2 ∣ b := by
    unfold score good at h
    split_ifs at h <;> omega
  have ga := Nat.gcd_dvd_left a b
  have gb := Nat.gcd_dvd_right a b
  have gc := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans full.1
  have ga' := (pow_dvd_pow_of_dvd (Nat.dvd_gcd gb gc) 2).trans full.2.1
  have gb' := (pow_dvd_pow_of_dvd (Nat.dvd_gcd gc ga) 2).trans full.2.2
  have pos := Nat.gcd_pos_of_pos_left b ha
  have le := Nat.le_of_dvd pos (Nat.dvd_gcd ga' gb')
  nlinarith

private def edge (a d : ℕ) := if a.gcd d = 1 then 1 else 0

private lemma extra (ab : a.gcd b = 1) (d : ℕ) : good a d b ≤ edge a d := by
  unfold good edge
  split
  · next h =>
      have div := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans h
      have one := Nat.dvd_gcd (Nat.gcd_dvd_left a d) div
      rw [ab] at one
      rw [ite_eq_left (Nat.eq_one_of_dvd_one one)]
  · exact Nat.zero_le _

private lemma with_fourth (ab : a.gcd b = 1) (d : ℕ) :
    score a b d ≤ 1 + edge a d + edge b d := by
  have ba : b.gcd a = 1 := (Nat.gcd_comm b a).trans ab
  have first : good a b d ≤ 1 := by unfold good; split <;> decide
  have flip : good d a b = good a d b := by unfold good; rw [Nat.gcd_comm d a]
  rw [score, flip]
  have := extra ab d
  have := extra ba d
  omega

private lemma full_score (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (full : 3 ≤ score a b c) (bad : ¬ Circle a b c d) :
    score a b c + score a b d + score a c d + score b c d ≤ 8 := by
  have ab := coprime ha full
  have bc := coprime (b := c) (c := a) hb (by unfold score at *; omega)
  have ac : a.gcd c = 1 := (Nat.gcd_comm a c).trans
    (coprime (c := b) hc (by unfold score at *; omega))
  have few : edge a d + edge b d + edge c d ≤ 1 := by
    unfold Circle at bad
    unfold edge
    split_ifs <;> first | decide | tauto
  have three : score a b c ≤ 3 := by
    unfold score good
    split_ifs <;> decide
  have := with_fourth ab d
  have := with_fourth ac d
  have := with_fourth bc d
  omega

private lemma upper (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (bad : ¬ Circle a b c d) : count a b c d ≤ 16 := by
  unfold count
  by_cases abc : 3 ≤ score a b c
  · have := full_score ha hb hc abc bad
    omega
  by_cases abd : 3 ≤ score a b d
  · have h : ¬ Circle a b d c := by
      unfold Circle at *
      rw [Nat.gcd_comm d c]
      tauto
    have := full_score ha hb hd abd h
    simp only [score, good, Nat.gcd_comm] at *
    omega
  by_cases acd : 3 ≤ score a c d
  · have h : ¬ Circle a c d b := by
      unfold Circle at *
      rw [Nat.gcd_comm d b, Nat.gcd_comm c b]
      tauto
    have := full_score ha hc hd acd h
    simp only [score, good, Nat.gcd_comm] at *
    omega
  by_cases bcd : 3 ≤ score b c d
  · have h : ¬ Circle b c d a := by
      unfold Circle at *
      rw [Nat.gcd_comm d a, Nat.gcd_comm c a, Nat.gcd_comm b a]
      tauto
    have := full_score hb hc hd bcd h
    simp only [score, good, Nat.gcd_comm] at *
    omega
  omega

public theorem solution :
    IsGreatest {n | ∃ a b c d : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
      ¬ Circle a b c d ∧ count a b c d = n} 16 := by
  constructor
  · exact ⟨1, 2, 3, 6, by decide, by decide, by decide, by decide,
      by unfold Circle; decide, by decide⟩
  · rintro _ ⟨a, b, c, d, ha, hb, hc, hd, bad, rfl⟩
    exact upper ha hb hc hd bad

end Bariz.Turkey.MO2018.P5
