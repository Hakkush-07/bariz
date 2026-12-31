module

public import Mathlib.Order.Bounds.Defs

import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.ModEq

/-!
# Turkey Team Selection Test 2025, Problem 4

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3529922p34307793)

## Restatement

Let $a,b,c$ be pairwise coprime positive integers with $a>bc$. For positive
integers $m<n$, call $m$ a grandson of $n$ if every pile of stones of total
mass $n$, each stone having mass $a$, $b$ or $c$, contains a collection of
stones of total mass $m$. Find the greatest positive integer with no grandsons.

## Solution

**Answer.** $abc$.

We prove that this holds even without the assumption $a>bc$. Consider three piles
of mass $abc$, each made of stones of just one kind. A grandson would be divisible by $a,b,c$,
hence by $abc$, which is impossible.

For $n>abc$, the Chinese remainder theorem gives a target $m$ with
$$
1\le m\le abc,\qquad m\equiv n\pmod a,\qquad bc\mid m.
$$
We will show that at least one of the three targets obtained by cycling $a,b,c$
works for every pile.

### When does a target work?

Call a mass *available* if it can be made with an unlimited supply of stones of
masses $b,c$, using at least one stone. Every unavailable mass is at most
$F=\max(0,bc-b-c)$. Indeed, for a positive unavailable mass $t$, take the multiple
of $b$ in $[0,bc)$ congruent to $t$ modulo $c$. It must exceed $t$, so
$t+c\le bc-b$.

We claim that **$n-m\ge 2F$ suffices**. Take any pile with $n=ax+by+cz$.
If $by+cz\le m$, keep all these stones and fill the difference with stones of
mass $a$. This works since the difference is divisible by $a$ and at most $ax$.

Otherwise write $by+cz=m+d$ with $d>0$ divisible by $a$. We may assume both
$by<m$ and $cz<m$, since either kind alone would otherwise suffice.

If $d$ is available, put $r=0$. Otherwise let $r$ be the largest unavailable
multiple of $a$. Then $d+r$ is available by maximality, and
$r\le F\le n-m-d=ax$ since $d\le F$. In both cases $r$ is unavailable,
$r\le ax$, and we can write $d+r=bu+cv$.

This representation fits the pile. Indeed, if $u>y$, then
$$
r=b(u-y)+c(v+m/c-z)
$$
would be available since $cz<m$. Similarly $v\le z$. Remove these $u,v$ stones
and keep exactly $r/a$ stones of mass $a$. The remaining mass is $m$.

### Why one of the three targets works

Write $n=abc+e$ and let $R_a=abc-m$, with $R_b,R_c$ defined cyclically.
Suppose all three targets fail. Then
$$
e+R_a=n-m<2F<2bc.
$$
Since $R_a$ is a nonnegative multiple of $bc$, we have $R_a\le bc$.
Likewise $R_b\le ca$ and $R_c\le ab$. All three gap bounds must be
positive, so each of $a,b,c$ is at least $2$.

Now $e+R_a+R_b+R_c$ is divisible by $a$ since $a$ divides $e+R_a$, $R_b$ and
$R_c$. By symmetry it is a positive multiple of $abc$. Consequently
$$
e+R_a\ge abc-ca-ab=aF\ge 2F,
$$
a contradiction. $\square$
-/

namespace Bariz.Turkey.TST2025.P4

/-- A single positive mass m below n must be attainable from every pile of mass n.
The three counts record how many stones of each mass remain. -/
@[expose] public def IsGrandson (a b c m n : ℕ) : Prop :=
  0 < m ∧ m < n ∧
    ∀ x y z : ℕ, a * x + (b * y + c * z) = n →
      ∃ u v w : ℕ, u ≤ x ∧ v ≤ y ∧ w ≤ z ∧ a * u + (b * v + c * w) = m

variable {a b c m n x y z d r : ℕ}

/-- Piles containing only one kind of stone force all three divisibilities. -/
lemma no_grandson (hab : a.Coprime b) (hac : a.Coprime c) (hbc : b.Coprime c) :
    ¬ IsGrandson a b c m (a * b * c) := by
  rintro ⟨pos, lt, keep⟩
  have da : a ∣ m := by
    obtain ⟨u, v, w, _, hv, hw, eq⟩ := keep (b * c) 0 0 (by simp [Nat.mul_assoc])
    rw [Nat.le_zero] at hv hw
    exact ⟨u, by simpa [hv, hw] using eq.symm⟩
  have db : b ∣ m := by
    obtain ⟨u, v, w, hu, _, hw, eq⟩ :=
      keep 0 (a * c) 0 (by simp [Nat.mul_left_comm, Nat.mul_assoc])
    rw [Nat.le_zero] at hu hw
    exact ⟨v, by simpa [hu, hw] using eq.symm⟩
  have dc : c ∣ m := by
    obtain ⟨u, v, w, hu, hv, _, eq⟩ := keep 0 0 (a * b) (by simp [Nat.mul_comm c])
    rw [Nat.le_zero] at hu hv
    exact ⟨w, by simpa [hu, hv] using eq.symm⟩
  exact Nat.not_dvd_of_pos_of_lt pos lt
    ((hac.mul_left hbc).mul_dvd_of_dvd_of_dvd (hab.mul_dvd_of_dvd_of_dvd da db) dc)

/-- Can a nonempty pile using just the last two masses weigh t? -/
def CanMake (b c t : ℕ) : Prop := 0 < t ∧ ∃ u v : ℕ, b * u + c * v = t

lemma CanMake.swap (h : CanMake b c r) : CanMake c b r := by
  obtain ⟨pos, u, v, eq⟩ := h
  exact ⟨pos, v, u, (Nat.add_comm _ _).trans eq⟩

/-- The two-coin bound. The smallest nonnegative multiple of b congruent to r
modulo c is at most bc − b. If it exceeds r, it does so by at least c. -/
lemma gap_bound (hb : 0 < b) (hc : 0 < c) (co : b.Coprime c) (gap : ¬ CanMake b c r) :
    r ≤ b * c - (b + c) := by
  rcases Nat.eq_zero_or_pos r with zero | pos
  · exact zero ▸ Nat.zero_le _
  let t := Nat.chineseRemainder co 0 r
  have lt : t.val < b * c := Nat.chineseRemainder_lt_mul co 0 r hb.ne' hc.ne'
  have db := Nat.modEq_zero_iff_dvd.mp t.property.1
  have step : t.val + b ≤ b * c :=
    (db.modEq_zero_nat.trans (Nat.dvd_mul_right b c).zero_modEq_nat).add_le_of_lt lt
  rcases le_or_gt t.val r with le | gt
  · obtain ⟨u, hu⟩ := db
    obtain ⟨v, hv⟩ := (Nat.modEq_iff_exists_eq_add le).mp t.property.2
    exact (gap ⟨pos, u, v, by rw [hv, hu]⟩).elim
  · have := t.property.2.symm.add_le_of_lt gt
    omega

/-- Increase d by a mass r available from the a-stones, until the other two
kinds can make d + r. Requiring that they cannot make r will force the
representation of d + r to fit inside the given pile. -/
lemma adjust (hb : 0 < b) (hc : 0 < c) (co : b.Coprime c) (pos : 0 < d) (dvd : a ∣ d)
    (room : 2 * (b * c - (b + c)) ≤ a * x + d) :
    ∃ r, a ∣ r ∧ r ≤ a * x ∧ ¬ CanMake b c r ∧ CanMake b c (d + r) := by
  classical
  have zero : ¬ CanMake b c 0 := fun h => (Nat.lt_irrefl 0) h.1
  by_cases ready : CanMake b c d
  · exact ⟨0, Nat.dvd_zero _, Nat.zero_le _, zero, ready⟩
  let P := fun t => a ∣ t ∧ ¬ CanMake b c t
  let r := Nat.findGreatest P (b * c - (b + c))
  have spec : P r := Nat.findGreatest_spec (Nat.zero_le _) ⟨Nat.dvd_zero a, zero⟩
  have bound : r ≤ b * c - (b + c) := Nat.findGreatest_le _
  have small := gap_bound hb hc co ready
  refine ⟨r, spec.1, by omega, spec.2, ?_⟩
  by_contra gap
  have le := gap_bound hb hc co gap
  exact Nat.findGreatest_is_greatest (show r < d + r by omega) le ⟨Nat.dvd_add dvd spec.1, gap⟩

/-- If removing u stones of mass b would require more than the available y,
the excess over y together with some stones of mass c would make r. -/
lemma removal_fits {u v : ℕ} (hb : 0 < b) (div : c ∣ m) (few : c * z < m)
    (total : b * y + c * z = m + d) (remove : b * u + c * v = d + r)
    (gap : ¬ CanMake b c r) : u ≤ y := by
  obtain ⟨k, rfl⟩ := div
  by_contra more
  have lt : b * y < b * u := Nat.mul_lt_mul_of_pos_left (by omega) hb
  apply gap
  refine ⟨by omega, u - y, k - z + v, ?_⟩
  rw [Nat.mul_add, Nat.mul_sub, Nat.mul_sub]
  omega

/-- When the b- and c-stones weigh more than m, decide which of them to remove. -/
lemma remove_excess (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (co : b.Coprime c)
    (db : b ∣ m) (dc : c ∣ m) (total : b * y + c * z = m + d) (pos : 0 < d)
    (dvd : a ∣ d) (room : 2 * (b * c - (b + c)) ≤ a * x + d) :
    ∃ u v w : ℕ, u ≤ x ∧ v ≤ y ∧ w ≤ z ∧ a * u + (b * v + c * w) = m := by
  rcases le_or_gt m (b * y) with enough | fewB
  · obtain ⟨v, eq⟩ := db
    exact ⟨0, v, 0, Nat.zero_le _, Nat.le_of_mul_le_mul_left (eq ▸ enough) hb,
      Nat.zero_le _, by simp [eq]⟩
  rcases le_or_gt m (c * z) with enough | fewC
  · obtain ⟨w, eq⟩ := dc
    exact ⟨0, 0, w, Nat.zero_le _, Nat.zero_le _,
      Nat.le_of_mul_le_mul_left (eq ▸ enough) hc, by simp [eq]⟩
  obtain ⟨r, ⟨u, rfl⟩, le, gap, _, v, w, remove⟩ := adjust hb hc co pos dvd room
  have hv := removal_fits hb dc fewC total remove gap
  have hw := removal_fits hc db fewB ((Nat.add_comm _ _).trans total)
    ((Nat.add_comm _ _).trans remove) (fun h => gap h.swap)
  refine ⟨u, y - v, z - w, Nat.le_of_mul_le_mul_left le ha, Nat.sub_le _ _, Nat.sub_le _ _, ?_⟩
  have bv := Nat.mul_le_mul_left b hv
  have cw := Nat.mul_le_mul_left c hw
  rw [Nat.mul_sub, Nat.mul_sub]
  omega

/-- A target works as soon as the mass to be removed is at least twice
the bound for the gaps of b and c. -/
lemma grandson_of_gap_bound (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (co : b.Coprime c)
    (pos : 0 < m) (lt : m < n) (residue : m ≡ n [MOD a]) (dvd : b * c ∣ m)
    (room : 2 * (b * c - (b + c)) ≤ n - m) : IsGrandson a b c m n := by
  refine ⟨pos, lt, ?_⟩
  intro x y z pile
  have same : m ≡ b * y + c * z [MOD a] := by
    simpa only [← pile, Nat.modEq_modulus_mul_add_iff] using residue
  rcases le_or_gt (b * y + c * z) m with small | big
  · obtain ⟨u, eq⟩ := (Nat.modEq_iff_exists_eq_add small).mp same.symm
    exact ⟨u, y, z, Nat.le_of_mul_le_mul_left (by omega) ha, le_rfl, le_rfl,
      (Nat.add_comm _ _).trans eq.symm⟩
  · have db := (Nat.dvd_mul_right b c).trans dvd
    have dc := (Nat.dvd_mul_left c b).trans dvd
    exact remove_excess ha hb hc co db dc (Nat.add_sub_of_le big.le).symm
      (Nat.sub_pos_of_lt big) same.dvd' (by omega)

/-- Choose a positive multiple of d congruent to n modulo a. If the Chinese
remainder theorem gives zero, take the full period instead. -/
lemma target {d : ℕ} (ha : 0 < a) (hd : 0 < d) (co : a.Coprime d) (n : ℕ) :
    ∃ m, 0 < m ∧ m ≤ a * d ∧ m ≡ n [MOD a] ∧ d ∣ m := by
  let r := Nat.chineseRemainder co n 0
  rcases Nat.eq_zero_or_pos r.val with zero | pos
  · have hn : 0 ≡ n [MOD a] := zero ▸ r.property.1
    exact ⟨a * d, Nat.mul_pos ha hd, le_rfl,
      (Nat.dvd_mul_right a d).modEq_zero_nat.trans hn, Nat.dvd_mul_left d a⟩
  · exact ⟨r.val, pos, (Nat.chineseRemainder_lt_mul co n 0 ha.ne' hd.ne').le,
      r.property.1, Nat.modEq_zero_iff_dvd.mp r.property.2⟩

/-- Write n = abc + e. If the target m fails, its shortfall r = abc − m
can only be 0 or bc, and the mass e + r to be removed is small. -/
lemma shortfall {e : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a.Coprime b) (hac : a.Coprime c) (hbc : b.Coprime c)
    (he : 0 < e) (eq : n = a * b * c + e) (none : ¬ ∃ m, IsGrandson a b c m n) :
    ∃ r, b * c ∣ r ∧ a ∣ e + r ∧ r ≤ b * c ∧ e + r < 2 * (b * c - (b + c)) := by
  obtain ⟨m, pos, bound, residue, dvd⟩ :=
    target ha (Nat.mul_pos hb hc) (hab.mul_right hac) n
  rw [← Nat.mul_assoc] at bound
  have small : n - m < 2 * (b * c - (b + c)) := by
    by_contra! room
    exact none ⟨m, grandson_of_gap_bound ha hb hc hbc pos (by omega) residue dvd room⟩
  let r := a * b * c - m
  have dr : b * c ∣ r := Nat.dvd_sub (by rw [Nat.mul_assoc]; exact Nat.dvd_mul_left _ _) dvd
  have diff : e + r = n - m := by unfold r; omega
  refine ⟨r, dr, diff.symm ▸ residue.dvd', ?_, by omega⟩
  have same : r ≡ b * c [MOD b * c] := dr.modEq_zero_nat.trans Nat.modulus_modEq_zero.symm
  exact same.le_of_lt_add (by omega)

/-- Cyclically relabel the three types of stone. -/
lemma IsGrandson.rotate (h : IsGrandson a b c m n) : IsGrandson b c a m n := by
  refine ⟨h.1, h.2.1, ?_⟩
  intro y z x pile
  obtain ⟨u, v, w, hu, hv, hw, eq⟩ := h.2.2 x y z (by rw [← pile]; ac_rfl)
  exact ⟨v, w, u, hv, hw, hu, by rw [← eq]; ac_rfl⟩

/-- Add the three shortfalls to e. The result is a positive multiple of abc. -/
lemma exists_grandson (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a.Coprime b) (hac : a.Coprime c) (hbc : b.Coprime c) (hn : a * b * c < n) :
    ∃ m, IsGrandson a b c m n := by
  by_contra none
  let e := n - a * b * c
  have he : 0 < e := Nat.sub_pos_of_lt hn
  have eq : n = a * b * c + e := (Nat.add_sub_of_le hn.le).symm
  obtain ⟨r, bcr, ar, _, small⟩ := shortfall ha hb hc hab hac hbc he eq none
  obtain ⟨s, cas, bs, boundS, smallB⟩ :=
    shortfall hb hc ha hbc hab.symm hac.symm he
      (eq.trans (by ac_rfl)) (fun ⟨m, h⟩ => none ⟨m, h.rotate.rotate⟩)
  obtain ⟨t, abt, ct, boundT, _⟩ :=
    shortfall hc ha hb hac.symm hbc.symm hab he
      (eq.trans (by ac_rfl)) (fun ⟨m, h⟩ => none ⟨m, h.rotate⟩)
  have da : a ∣ e + r + s + t :=
    Nat.dvd_add (Nat.dvd_add ar ((Nat.dvd_mul_left a c).trans cas))
      ((Nat.dvd_mul_right a b).trans abt)
  have db : b ∣ e + r + s + t := by
    rw [Nat.add_right_comm e r s]
    exact Nat.dvd_add (Nat.dvd_add bs ((Nat.dvd_mul_right b c).trans bcr))
      ((Nat.dvd_mul_left b a).trans abt)
  have dc : c ∣ e + r + s + t := by
    rw [show e + r + s + t = e + t + r + s by ac_rfl]
    exact Nat.dvd_add (Nat.dvd_add ct ((Nat.dvd_mul_left c b).trans bcr))
      ((Nat.dvd_mul_right c a).trans cas)
  have lower : a * b * c ≤ e + r + s + t :=
    Nat.le_of_dvd (by omega)
      ((hac.mul_left hbc).mul_dvd_of_dvd_of_dvd (hab.mul_dvd_of_dvd_of_dvd da db) dc)
  -- The other shortfalls contribute at most ac and ab.
  have two : 2 ≤ a := by
    by_contra lt
    have one : a = 1 := by omega
    rw [one, Nat.mul_one] at smallB
    omega
  have large : a * (b * c - (b + c)) ≤ e + r := by
    rw [Nat.mul_sub, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm a c]
    omega
  exact small.not_ge ((Nat.mul_le_mul_right _ two).trans large)

/-- The maximum only requires positivity and pairwise coprimality. -/
public theorem greatest_without_grandson (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a.Coprime b) (hac : a.Coprime c) (hbc : b.Coprime c) :
    IsGreatest {n : ℕ | 0 < n ∧ ¬ ∃ m, IsGrandson a b c m n} (a * b * c) := by
  constructor
  · refine ⟨Nat.mul_pos (Nat.mul_pos ha hb) hc, ?_⟩
    rintro ⟨m, hm⟩
    exact no_grandson hab hac hbc hm
  · intro n hn
    exact le_of_not_gt fun gt => hn.2 (exists_grandson ha hb hc hab hac hbc gt)

public theorem solution (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a.Coprime b) (hac : a.Coprime c) (hbc : b.Coprime c) (_large : b * c < a) :
    IsGreatest {n : ℕ | 0 < n ∧ ¬ ∃ m, IsGrandson a b c m n} (a * b * c) :=
  greatest_without_grandson a b c ha hb hc hab hac hbc

end Bariz.Turkey.TST2025.P4
