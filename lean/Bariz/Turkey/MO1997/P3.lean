module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# Turkey Mathematical Olympiad 1997, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h433824p2451062)

## Restatement

Let $n>1$ be odd. Each of $n$ voters ranks $k$ candidates without ties.
For each candidate $a$, let $l_a$ be the least $l$ such that a majority
of the voters place $a$ among their first $l$ choices. If exactly one
candidate minimizes $l_a$, this candidate wins by majoritarian
compromise. We consider only elections with such a unique winner.

A system of weights $w_1\ge\cdots\ge w_k\ge0$ awards a candidate $w_i$
points for each vote in position $i$. It represents majoritarian compromise
if the winner always scores strictly more than each other candidate.

Determine when such a system exists (a) for $k=3$, (b) for $k>3$.

## Solution

Write $n=2m+1$. With three candidates, at least two occur in the top two
positions more than $m$ times. Otherwise the $4m+2$ places would contain
at most $2m+1+m+m$ names. So a unique winner must have a majority of
first places, and $(1,0,0)$ works.

For four candidates and three voters, $(5,2,0,0)$ works. A winner with
two first places scores at least $10$, while any rival scores at most
$5+2+2=9$. Otherwise each rival occurs at most once in the top two,
so the winner occupies three of the six places and scores at least $6$.
Each rival scores at most $5$.

We show there are no other cases. Suppose $k\ge4$. Place $A$ first and
$B$ second on $m+1$ ballots, and $B$ first and $A$ fourth on the rest.
Since $A$ wins, we need
$$
w_1-w_2>m(w_2-w_4).
$$
Now place $A$ second on every ballot. Give $B,C,D$ respectively $m,m,1$
first places and put $B$ third whenever not first. Again $A$ wins, so
$$
m(w_1-w_2)<(m+1)(w_2-w_3).
$$
For $m\ge2$ these inequalities contradict $m^2\ge m+1$ and $w_3\ge w_4$.

Finally let $m=1$ and $k\ge5$. Use the following three ballots, listed
from first to last, placing any other candidates below these five.
$$
BACDE,\quad CABDE,\quad DEBAC.
$$
Here $A$ wins with two second places, so $2w_2+w_4>w_1+2w_3$.
Together with $w_1-w_2>w_2-w_4$ this would give $w_4>w_3$. $\square$

## Formalization

Candidates and positions are numbered from zero. We use any cutoff at
which just one candidate has a majority. Such a candidate necessarily
reached a majority before every other candidate.
-/

namespace Bariz.Turkey.MO1997.P3

open Finset

public abbrev Ballot := ℕ → ℕ
public abbrev Profile := List Ballot

public def Ranking (k : ℕ) (r : Ballot) : Prop :=
  (∀ i < k, r i < k) ∧ ∀ i < k, ∀ j < k, r i = r j → i = j

public def votes (L : Profile) (a t : ℕ) : ℕ :=
  (L.map fun r => if r a < t then 1 else 0).sum

public noncomputable def score (L : Profile) (w : ℕ → ℝ) (a : ℕ) :=
  (L.map fun r => w (r a)).sum

public def Wins (L : Profile) (k m a : ℕ) : Prop :=
  a < k ∧ ∃ t, m < votes L a t ∧ ∀ b < k, b ≠ a → votes L b t ≤ m

public def Represents (k m : ℕ) (w : ℕ → ℝ) : Prop :=
  (∀ i < k, 0 ≤ w i) ∧ (∀ i j, i ≤ j → j < k → w j ≤ w i) ∧
  ∀ L : Profile, L.length = 2 * m + 1 → (∀ r ∈ L, Ranking k r) →
    ∀ a, Wins L k m a → ∀ b < k, b ≠ a → score L w b < score L w a

private lemma votes_le (L : Profile) (a t : ℕ) : votes L a t ≤ L.length := by
  induction L with
  | nil => simp [votes]
  | cons r L ih =>
    simp only [votes, List.map_cons, List.sum_cons, List.length_cons] at *
    split <;> omega

private lemma mono (L : Profile) (a : ℕ) {s t : ℕ} (st : s ≤ t) :
    votes L a s ≤ votes L a t := by
  induction L with
  | nil => simp [votes]
  | cons r L ih =>
    simp only [votes, List.map_cons, List.sum_cons] at *
    split_ifs <;> omega

-- Count the top two places by voters, then by candidates.
private lemma slots {L : Profile} {k : ℕ} (hk : 2 ≤ k)
    (rank : ∀ r ∈ L, Ranking k r) : ∑ a ∈ range k, votes L a 2 = 2 * L.length := by
  induction L with
  | nil => simp [votes]
  | cons r L ih =>
    obtain ⟨bound, inj⟩ := rank r (by simp)
    have distinct : Set.InjOn r (range k) :=
      fun i hi j hj => inj i (mem_range.mp hi) j (mem_range.mp hj)
    have onto : (range k).image r = range k := by
      refine eq_of_subset_of_card_le (image_subset_iff.mpr (fun i hi =>
        mem_range.mpr (bound i (mem_range.mp hi)))) ?_
      rw [card_image_of_injOn distinct]
    have two : ∑ a ∈ range k, (if r a < 2 then 1 else 0 : ℕ) = 2 := by
      rw [← sum_image (f := fun i => if i < 2 then (1 : ℕ) else 0) distinct, onto, ← sum_filter]
      have eq : ((range k).filter fun i => i < 2) = range 2 := by
        ext i; simp; omega
      simp [eq]
    have row (a) : votes (r :: L) a 2 = (if r a < 2 then 1 else 0) + votes L a 2 := rfl
    simp_rw [row]
    rw [sum_add_distrib, two, ih (fun b hb => rank b (List.mem_cons_of_mem _ hb)),
      List.length_cons]
    omega

private lemma popular {L : Profile} {k m a t : ℕ} (hk : 2 ≤ k) (ha : a < k)
    (rank : ∀ r ∈ L, Ranking k r) (ht : 2 ≤ t)
    (others : ∀ b < k, b ≠ a → votes L b t ≤ m) :
    2 * L.length ≤ votes L a 2 + (k - 1) * m := by
  let s := (range k).erase a
  have size : #s = k - 1 := by simp [s, ha]
  have bound : ∑ b ∈ s, votes L b 2 ≤ ∑ _b ∈ s, m := by
    apply sum_le_sum
    intro b hb
    obtain ⟨ne, h⟩ := mem_erase.mp hb
    exact (mono L b ht).trans (others b (mem_range.mp h) ne)
  rw [sum_const, size, smul_eq_mul] at bound
  rw [← slots hk rank, ← add_sum_erase _ _ (mem_range.mpr ha)]
  exact Nat.add_le_add_left bound _

private noncomputable def weights (u v : ℝ) (i : ℕ) :=
  (if i < 1 then u else 0) + (if i < 2 then v else 0)

private lemma tally (L : Profile) (u v : ℝ) (a : ℕ) :
    score L (weights u v) a = u * votes L a 1 + v * votes L a 2 := by
  induction L with
  | nil => simp [score, votes]
  | cons r L ih =>
    simp only [score, votes, List.map_cons, List.sum_cons, Nat.cast_add] at *
    rw [ih]
    unfold weights
    split_ifs <;> simp <;> ring

private lemma positive (m : ℕ) : Represents 3 m (weights 1 0) := by
  refine ⟨fun i _ => ?_, fun i j hij _ => ?_, ?_⟩
  · unfold weights; split_ifs <;> norm_num
  · unfold weights; split_ifs <;> first | omega | norm_num
  intro L len rank a h b hb ne
  obtain ⟨ha, t, win, other⟩ := h
  have early : t ≤ 1 := by
    by_contra! big
    have := popular (by decide : 2 ≤ 3) ha rank big other
    have := votes_le L a 2
    omega
  have ht : t = 1 := by
    have zero : votes L a 0 = 0 := by simp [votes]
    by_contra h
    rw [show t = 0 by omega, zero] at win
    omega
  subst t
  rw [tally, tally]
  simpa using (other b hb ne).trans_lt win

private lemma exceptional : Represents 4 1 (weights 3 2) := by
  refine ⟨fun i _ => ?_, fun i j hij _ => ?_, ?_⟩
  · unfold weights; split_ifs <;> norm_num
  · unfold weights; split_ifs <;> first | omega | norm_num
  intro L len rank a h b hb ne
  obtain ⟨ha, t, win, other⟩ := h
  have rival := other b hb ne
  rw [tally, tally]
  have inequality : 3 * votes L b 1 + 2 * votes L b 2 <
      3 * votes L a 1 + 2 * votes L a 2 := by
    by_cases ht : 2 ≤ t
    · have := popular (by decide : 2 ≤ 4) ha rank ht other
      have := mono L b ht
      have := mono L b (show 1 ≤ t by omega)
      omega
    · have zero : votes L a 0 = 0 := by simp [votes]
      have ht' : t = 1 := by
        by_contra h
        rw [show t = 0 by omega, zero] at win
        omega
      subst t
      have := votes_le L b 2
      have := mono L a (show 1 ≤ 2 by decide)
      omega
  exact_mod_cast inequality

-- A ballot permuting the first d positions leaves all later candidates fixed.
private def extend {d : ℕ} (f : Fin d → Fin d) (i : ℕ) : ℕ :=
  if h : i < d then (f ⟨i, h⟩).val else i

private lemma valid {d k : ℕ} (dk : d ≤ k) (f : Fin d → Fin d)
    (inj : ∀ i j, f i = f j → i = j) : Ranking k (extend f) := by
  constructor
  · intro i hi; unfold extend; split <;> omega
  · intro i hi j hj e
    unfold extend at e
    split_ifs at e with h₁ h₂
    · exact congrArg Fin.val (inj _ _ (Fin.ext e))
    all_goals omega

private def band (r : Ballot) (n : ℕ) : Profile := List.replicate n r

private lemma voting (r s u : Ballot) (a t i j l : ℕ) :
    votes (band r i ++ band s j ++ band u l) a t =
    (if r a < t then i else 0) + (if s a < t then j else 0) +
    (if u a < t then l else 0) := by
  simp [votes, band, List.sum_replicate, add_assoc]

private lemma scoring (r s u : Ballot) (a i j l : ℕ) (w : ℕ → ℝ) :
    score (band r i ++ band s j ++ band u l) w a =
    i * w (r a) + j * w (s a) + l * w (u a) := by
  simp [score, band, List.sum_replicate, add_assoc]

private lemma rankings {r s u : Ballot} {k i j l : ℕ}
    (a : Ranking k r) (b : Ranking k s) (c : Ranking k u) :
    ∀ v ∈ band r i ++ band s j ++ band u l, Ranking k v := by
  intro v hv
  simp only [band, List.mem_append, List.mem_replicate] at hv
  rcases hv with ((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) <;> assumption

variable {k m : ℕ} {w : ℕ → ℝ}

private lemma first (hk : 4 ≤ k) (h : Represents k m w) :
    m * (w 1 - w 3) < w 0 - w 1 := by
  let r := extend (![0, 1, 2, 3] : Fin 4 → Fin 4)
  let s := extend (![3, 0, 1, 2] : Fin 4 → Fin 4)
  have vr : Ranking k r := valid hk _ (by decide)
  have vs : Ranking k s := valid hk _ (by decide)
  let L := band r (m + 1) ++ band s m ++ band s 0
  have win : Wins L k m 0 := by
    refine ⟨by omega, 1, ?_, ?_⟩
    · unfold L
      rw [voting]
      change m < (if 0 < 1 then m + 1 else 0) + (if 3 < 1 then m else 0) + _
      simp
    intro b hb ne
    have no : ¬ r b < 1 := by
      intro e
      have ez : r b = r 0 := by change r b = 0; omega
      exact ne (vr.2 b hb 0 (by omega) ez)
    unfold L
    rw [voting]
    simp [no]
    split <;> omega
  have len : L.length = 2 * m + 1 := by simp [L, band]; omega
  have e := h.2.2 L len (rankings vr vs vs) 0 win 1 (by omega) (by decide)
  unfold L at e
  rw [scoring, scoring] at e
  change (↑(m + 1) : ℝ) * w 1 + m * w 0 + (↑(0 : ℕ) : ℝ) * w 0 <
    (↑(m + 1) : ℝ) * w 0 + m * w 3 + (↑(0 : ℕ) : ℝ) * w 3 at e
  push_cast at e
  linarith

private lemma second (hk : 4 ≤ k) (hm : 1 ≤ m) (h : Represents k m w) :
    m * (w 0 - w 1) < (m + 1) * (w 1 - w 2) := by
  let r := extend (![1, 0, 2, 3] : Fin 4 → Fin 4)
  let s := extend (![1, 2, 0, 3] : Fin 4 → Fin 4)
  let u := extend (![1, 2, 3, 0] : Fin 4 → Fin 4)
  have vr : Ranking k r := valid hk _ (by decide)
  have vs : Ranking k s := valid hk _ (by decide)
  have vu : Ranking k u := valid hk _ (by decide)
  let L := band r m ++ band s m ++ band u 1
  have win : Wins L k m 0 := by
    refine ⟨by omega, 2, ?_, ?_⟩
    · unfold L
      rw [voting]
      simp only [show r 0 = 1 by rfl, show s 0 = 1 by rfl, show u 0 = 1 by rfl]
      simp
      omega
    intro b hb ne
    unfold L
    rw [voting]
    have place (p : Ballot) (v : Ranking k p) (x : ℕ) (hx : x < k)
        (a : p 0 = 1) (d : p x = 0) (top : p b < 2) : b = x := by
      have no : p b ≠ p 0 := fun eq => ne (v.2 b hb 0 (by omega) eq)
      exact v.2 b hb x hx (by omega)
    have := place r vr 1 (by omega) rfl rfl
    have := place s vs 2 (by omega) rfl rfl
    have := place u vu 3 (by omega) rfl rfl
    split_ifs <;> omega
  have len : L.length = 2 * m + 1 := by simp [L, band]; omega
  have e := h.2.2 L len (rankings vr vs vu) 0 win 1 (by omega) (by decide)
  unfold L at e
  rw [scoring, scoring] at e
  change (m : ℝ) * w 0 + m * w 2 + (↑(1 : ℕ) : ℝ) * w 2 <
    m * w 1 + m * w 1 + (↑(1 : ℕ) : ℝ) * w 1 at e
  push_cast at e
  linarith

private lemma tiny (hk : 5 ≤ k) (h : Represents k 1 w) : False := by
  let r := extend (![1, 0, 2, 3, 4] : Fin 5 → Fin 5)
  let s := extend (![1, 2, 0, 3, 4] : Fin 5 → Fin 5)
  let u := extend (![3, 2, 4, 0, 1] : Fin 5 → Fin 5)
  have vr : Ranking k r := valid hk _ (by decide)
  have vs : Ranking k s := valid hk _ (by decide)
  have vu : Ranking k u := valid hk _ (by decide)
  let L := band r 1 ++ band s 1 ++ band u 1
  have win : Wins L k 1 0 := by
    refine ⟨by omega, 2, by unfold L r s u; decide, ?_⟩
    intro b _ ne
    by_cases small : b < 5
    · have cases' : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 := by omega
      rcases cases' with rfl | rfl | rfl | rfl <;> (unfold L r s u; decide)
    unfold L
    rw [voting]
    simp [r, s, u, extend, small, show ¬b < 2 by omega]
  have e := h.2.2 L rfl (rankings vr vs vu) 0 win 1 (by omega) (by decide)
  unfold L at e
  rw [scoring, scoring] at e
  simp only [Nat.cast_one, one_mul] at e
  change w 0 + w 2 + w 2 < w 1 + w 1 + w 3 at e
  have a := first (by omega : 4 ≤ k) h
  norm_num at a
  linarith [h.2.1 2 3 (by decide) (by omega)]

public theorem solution (m : ℕ) (hm : 1 ≤ m) :
    (∃ w, Represents 3 m w) ∧ ∀ k ≥ 4, (∃ w, Represents k m w) ↔ m = 1 ∧ k = 4 := by
  refine ⟨⟨_, positive m⟩, fun k hk => ⟨?_, ?_⟩⟩
  · rintro ⟨w, h⟩
    by_cases one : m = 1
    · subst m
      exact ⟨rfl, by by_contra ne; exact tiny (by omega : 5 ≤ k) h⟩
    have b : (2 : ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
    have gap := h.2.1 1 2 (by decide) (by omega)
    have last := h.2.1 2 3 (by decide) (by omega)
    have aux : (m : ℝ) ^ 2 ≥ m + 1 := by nlinarith
    have c := mul_lt_mul_of_pos_left (first hk h) (show 0 < (m : ℝ) by linarith)
    have d := mul_le_mul_of_nonneg_right aux (sub_nonneg.mpr gap)
    have e := mul_le_mul_of_nonneg_left last (sq_nonneg (m : ℝ))
    nlinarith only [c, d, e, second hk hm h]
  · rintro ⟨rfl, rfl⟩
    exact ⟨_, exceptional⟩

end Bariz.Turkey.MO1997.P3
