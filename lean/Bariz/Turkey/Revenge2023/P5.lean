module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Order.Bounds.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.ByContra

/-!
# Turkey Olympic Revenge 2023, Problem 5

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3027453p27229812)

## Restatement

Players $A$ and $B$ play a game with ten cups, each containing ten pebbles.
Player $A$ cannot see the cups. In each round $B$ takes one pebble from
each remaining cup and redistributes these pebbles as $A$ requests. Then
$B$ announces the number of pebbles in each cup, destroys the empty cups
and secretly interchanges two remaining cups.

What is the largest number of cups that $A$ can guarantee will be
destroyed in finitely many rounds?

Proposed by Emre Osman

## Solution

**Answer.** Six.

While $k\ge5$ cups remain, choose two reported cups with $a,b$ pebbles
maximizing $3a+2b$. Ask that their positions receive $2,k-2$ pebbles
respectively. If the first cup gets fewer than two pebbles, it must
have been swapped with some third cup. The second cup then gets all
$k-2\ge3$ pebbles.

Thus either $a$ increases by at least one and $b$ decreases by at most
one, or $b$ increases by at least two and $a$ decreases by at most one.
If no cup is destroyed, the maximum of $3a+2b$ strictly increases, since
even the same pair has a higher value. Thus some cup must eventually
be destroyed as there are only $100$ pebbles. Repeat to reach at most
four cups.

Conversely, $B$ can maintain four cups with at least $3,3,2,1$ pebbles.
Since a guarantee must work for each possible secret swap, we can choose
a swap knowing the request that $A$ will make from the report. Swapping
two cups amounts to interchanging the amounts allocated to them.

Choose a largest cup $E$ and cups $A_1,A_2$ with at least $3,2$ pebbles
respectively. Among the other cups choose $C$ with the largest allocation.
Call the four allocations $e,a,b,c$. After removing a pebble, $E$ still
has at least nine, and $A_1,A_2,C$ have at least $2,1,0$. We need three
cups besides $E$ with at least $3,2,1$.

If any allocation is at least three, give it to $C$ by a swap. If $C$
already gets it, swap two other cups. Now assume all allocations are
at most two.

If $c=2$, we can make sure $A_1$ gets at least one pebble. For
$b\ge1$, swap $A_1,A_2$. For $b=0$ and $a\ge1$, swap $E,A_2$.
If $a=b=0$, some cup outside $A_1,A_2,C$ gets a positive allocation
since at least four pebbles are being distributed. Swap it with $A_1$.

For $c\le1$, the $k-4$ other cups get at most one pebble each by our
choice of $C$. Thus $e+a+b+c\ge4$.

If $c=1$, at least two of $e,a,b$ must be positive. Put positive
allocations at $A_1,A_2$, swapping these two if both already receive
some.

If $c=0$ and $e=0$, we have $a=b=2$, so swap $A_2,C$. Otherwise swap
$E,C$. If $e=1$, then both $a,b$ are positive. If $e=2$, then either
$a\ge1$ or $b=2$ provides the third pebble at one of $A_1,A_2$.

This proves the invariant. The initial swap is immaterial since the cups
are identical. $\square$
-/

namespace Bariz.Turkey.Revenge2023.P5

open Finset

public abbrev Cup := Fin 10
public abbrev State := Cup → ℕ

@[expose] public def live (x : State) := univ.filter fun i => x i ≠ 0

@[expose] public def Allowed (x g : State) :=
  (∑ i, g i) = (live x).card ∧ ∀ i, x i = 0 → g i = 0

/-- The report at each position after interchanging i,j, removing one
pebble from each remaining cup and distributing the requested amounts. -/
@[expose] public def report (x g : State) (i j : Cup) : State :=
  fun p => x (Equiv.swap i j p) - 1 + g p

/-- A chooses a request using the report, and must cover every hidden
transposition. At the initial report all cups have identical contents. -/
public inductive Forces (d : ℕ) : State → Prop where
  | done {x} (enough : (live x).card + d ≤ 10) : Forces d x
  | play {x g} (legal : Allowed x g) (two : 2 ≤ (live x).card)
      (all : ∀ i ∈ live x, ∀ j ∈ live x, i ≠ j → Forces d (report x g i j)) : Forces d x

variable {x g : State} {a b i j : Cup}

lemma live_iff : i ∈ live x ↔ x i ≠ 0 := by simp [live]

/-- Tracking the old cups rather than the positions, the swap exchanges
the two requested amounts. This view is used only in the proof. -/
def after (x g : State) (i j : Cup) : State :=
  fun p => x p - 1 + g (Equiv.swap i j p)

lemma report_swap (p : Cup) : report x g i j (Equiv.swap i j p) = after x g i j p := by
  simp [report, after]

lemma live_swap {p : Cup} :
    Equiv.swap i j p ∈ live (report x g i j) ↔ p ∈ live (after x g i j) := by
  rw [live_iff, live_iff, report_swap]

lemma live_count : (live (report x g i j)).card = (live (after x g i j)).card := by
  symm
  apply card_bij' (fun p _ => Equiv.swap i j p) (fun p _ => Equiv.swap i j p)
  · exact fun _ hp => live_swap.mpr hp
  · intro p hp
    apply live_swap.mp
    simpa using hp
  · simp
  · simp

lemma report_total (sum : ∑ p, after x g i j p = 100) : ∑ p, report x g i j p = 100 := by
  rw [← Equiv.sum_comp (Equiv.swap i j)]
  simp only [report_swap, sum]

lemma sum_live (ok : Allowed x g) : ∑ i ∈ live x, g i = (live x).card := by
  rw [← ok.1]
  exact sum_subset (subset_univ _) fun i _ hi =>
    ok.2 _ (by simpa only [live_iff, not_not] using hi)

lemma exchange (hi : i ∈ live x) (hj : j ∈ live x) (p : Cup) (hp : x p = 0) :
    Equiv.swap i j p = p := by
  rw [live_iff] at hi hj
  exact Equiv.swap_apply_of_ne_of_ne (by rintro rfl; contradiction) (by rintro rfl; contradiction)

lemma total (ok : Allowed x g) (sum : ∑ i, x i = 100) :
    ∑ p, after x g i j p = 100 := by
  have h : ∑ p, (x p - 1) + (live x).card = 100 := by
    rw [show (live x).card = ∑ p, if x p ≠ 0 then 1 else 0 by rw [sum_boole]; rfl,
      ← sum_add_distrib, ← sum]
    apply sum_congr rfl
    intro p _
    split <;> omega
  simp only [after, sum_add_distrib, Equiv.sum_comp, ok.1, h]

lemma fewer (ok : Allowed x g) (hi : i ∈ live x) (hj : j ∈ live x) :
    live (after x g i j) ⊆ live x := by
  intro p hp
  rw [live_iff] at hp ⊢
  intro e
  simp [after, e, exchange hi hj p e, ok.2 p e] at hp

def request (x : State) (a b : Cup) : State :=
  fun p => (if p = a then 2 else 0) + (if p = b then (live x).card - 2 else 0)

lemma legal (ha : a ∈ live x) (hb : b ∈ live x) (many : 5 ≤ (live x).card) :
    Allowed x (request x a b) := by
  constructor
  · simp [request, sum_add_distrib]
    omega
  · intro p hp
    rw [live_iff] at ha hb
    have na : p ≠ a := by rintro rfl; contradiction
    have nb : p ≠ b := by rintro rfl; contradiction
    simp [request, na, nb]

lemma progress (ne : a ≠ b) (many : 5 ≤ (live x).card) (i j : Cup) :
    let y := after x (request x a b) i j
    3 * x a + 2 * x b < 3 * y a + 2 * y b := by
  have cases : Equiv.swap i j a = a ∨ Equiv.swap i j a = b ∨ Equiv.swap i j b = b := by
    by_cases p : a = i
    · subst i
      by_cases q : b = j
      · subst j; simp
      exact .inr (.inr (Equiv.swap_apply_of_ne_of_ne ne.symm q))
    by_cases q : a = j
    · subst j
      by_cases r : b = i
      · subst i; simp
      exact .inr (.inr (Equiv.swap_apply_of_ne_of_ne r ne.symm))
    exact .inl (Equiv.swap_apply_of_ne_of_ne p q)
  dsimp only [after, request]
  split_ifs <;> first | omega | rcases cases with h | h | h <;> contradiction

def rank (x : State) (a b : Cup) := 501 * (live x).card - (3 * x a + 2 * x b)

lemma step_rank {y : State} (sum : ∑ i, y i = 100)
    (many : 5 ≤ (live x).card) (incl : live y ⊆ live x)
    (more : 3 * x a + 2 * x b < 3 * y a + 2 * y b) (s : ∑ i, x i = 100)
    (h : 5 ≤ (live y).card) (ha : a ∈ live x) (hb : b ∈ live x) (ne : a ≠ b) :
    ∃ p ∈ live y, ∃ q ∈ live y, p ≠ q ∧ rank y p q < rank x a b := by
  have bound (z : State) (hz : ∑ i, z i = 100) (p : Cup) : z p ≤ 100 := by
    rw [← hz]
    exact single_le_sum (f := z) (fun _ _ => Nat.zero_le _) (mem_univ p)
  have l := bound x s a
  have r := bound x s b
  rcases (card_le_card incl).eq_or_lt with e | e
  · have same := eq_of_subset_of_card_le incl e.ge
    have ay : a ∈ live y := by rw [same]; exact ha
    have by' : b ∈ live y := by rw [same]; exact hb
    refine ⟨a, ay, b, by', ne, ?_⟩
    unfold rank
    rw [same]
    have l' := bound y sum a
    have r' := bound y sum b
    omega
  · obtain ⟨p, hp, q, hq, pq⟩ := one_lt_card.mp (show 1 < (live y).card by omega)
    exact ⟨_, hp, _, hq, pq, by unfold rank; omega⟩

lemma force_six (s : ∑ i, x i = 100) (ha : a ∈ live x) (hb : b ∈ live x) (ne : a ≠ b) :
    Forces 6 x := by
  induction r : rank x a b using Nat.strong_induction_on generalizing x a b with
  | ind k ih =>
    by_cases many : 5 ≤ (live x).card
    · have ok := legal ha hb many
      apply Forces.play ok (by omega)
      intro i hi j hj _
      have sum := total (i := i) (j := j) ok s
      by_cases h : 5 ≤ (live (after x (request x a b) i j)).card
      · obtain ⟨p, hp, q, hq, diff, lt⟩ :=
          step_rank sum many (fewer ok hi hj) (progress ne many i j) s h ha hb ne
        refine ih _ (lt.trans_eq r) (report_total sum) (live_swap.mpr hp) (live_swap.mpr hq)
          ((Equiv.swap i j).injective.ne diff) ?_
        simp only [rank, live_count, report_swap]
      · exact .done (by rw [live_count]; omega)
    · exact .done (by omega)

/-- Whatever cup we set aside, three more meet the stated bounds. -/
def Guard (x : State) :=
  ∀ e, ∃ a b c, a ≠ e ∧ b ≠ e ∧ c ≠ e ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    3 ≤ x a ∧ 2 ≤ x b ∧ 1 ≤ x c

variable {e c : Cup}

lemma guard_report (h : Guard (after x g i j)) : Guard (report x g i j) := by
  intro p
  obtain ⟨e, rfl⟩ := (Equiv.swap i j).surjective p
  obtain ⟨a, b, c, old⟩ := h e
  refine ⟨Equiv.swap i j a, Equiv.swap i j b, Equiv.swap i j c, ?_⟩
  simpa only [ne_eq, Equiv.apply_eq_iff_eq, report_swap] using old

lemma guard_of (ae : a ≠ e) (be : b ≠ e) (ce : c ≠ e) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (he : 3 ≤ x e) (ha : 3 ≤ x a) (hb : 2 ≤ x b) (hc : 1 ≤ x c) : Guard x := by
  intro p
  by_cases pa : a = p
  · exact ⟨e, b, c, by grind⟩
  by_cases pb : b = p
  · exact ⟨a, e, c, by grind⟩
  by_cases pc : c = p
  · exact ⟨a, b, e, by grind⟩
  exact ⟨a, b, c, pa, pb, pc, ab, ac, bc, ha, hb, hc⟩

lemma guard_four (safe : Guard x) : 4 ≤ (live x).card := by
  obtain ⟨p, _, _, _, _, _, _, _, _, hp, _⟩ := safe 0
  obtain ⟨a, b, c, ap, bp, cp, ab, ac, bc, ha, hb, hc⟩ := safe p
  have sub : {a, b, c, p} ⊆ live x := by
    simp only [insert_subset_iff, singleton_subset_iff, live_iff]
    omega
  simpa [ap, bp, cp, ab, ac, bc] using card_le_card sub

lemma reserve (ok : Allowed x g) (he : e ∈ live x) (ha : a ∈ live x) (hb : b ∈ live x)
    (hc : c ∈ live x) (ae : a ≠ e) (be : b ≠ e) (ce : c ≠ e)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (small : ∀ p ∈ live x, p ≠ e → p ≠ a → p ≠ b → p ≠ c → g p ≤ 1) :
    4 ≤ g e + g a + g b + g c := by
  have ma : a ∈ (live x).erase e := mem_erase.mpr ⟨ae, ha⟩
  have mb : b ∈ ((live x).erase e).erase a := by simp [ab.symm, be, hb]
  have mc : c ∈ (((live x).erase e).erase a).erase b := by simp [ac.symm, bc.symm, ce, hc]
  have h := sum_live ok
  rw [← add_sum_erase _ g he, ← add_sum_erase _ g ma, ← add_sum_erase _ g mb,
      ← add_sum_erase _ g mc] at h
  have bound : ∑ p ∈ ((((live x).erase e).erase a).erase b).erase c, g p ≤
      ∑ _p ∈ ((((live x).erase e).erase a).erase b).erase c, (1 : ℕ) := by
    apply sum_le_sum
    intro p hp
    simp only [mem_erase] at hp
    exact small p hp.2.2.2.2 hp.2.2.2.1 hp.2.2.1 hp.2.1 hp.1
  simp [card_erase_of_mem mc, card_erase_of_mem mb,
    card_erase_of_mem ma, card_erase_of_mem he] at bound
  have : 0 < ((((live x).erase e).erase a).erase b).card := card_pos.mpr ⟨_, mc⟩
  rw [card_erase_of_mem mb, card_erase_of_mem ma, card_erase_of_mem he] at this
  omega

lemma donor (ok : Allowed x g) (safe : Guard x) (ha : a ∈ live x) (hb : b ∈ live x)
    (hc : c ∈ live x) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (small : g a + g b + g c ≤ 3) :
    ∃ p ∈ live x, p ≠ a ∧ p ≠ b ∧ p ≠ c ∧ 1 ≤ g p := by
  by_contra! h
  have sub : {a,b,c} ⊆ live x := by
    simp only [insert_subset_iff, singleton_subset_iff]
    exact ⟨ha, hb, hc⟩
  have eq : ∑ p ∈ ({a,b,c} : Finset Cup), g p = (live x).card := by
    rw [← sum_live ok]
    apply sum_subset sub
    intro p hp hn
    simp only [mem_insert, mem_singleton, not_or] at hn
    have := h p hp hn.1 hn.2.1 hn.2.2
    omega
  simp [ab, ac, bc] at eq
  have := guard_four safe
  omega

def Reply (x g : State) :=
  ∃ i ∈ live x, ∃ j ∈ live x, i ≠ j ∧ Guard (after x g i j)

def Enough (u v w : ℕ) :=
  3 ≤ w ∨ (2 ≤ w ∧ (1 ≤ u ∨ 2 ≤ v)) ∨ (1 ≤ w ∧ 1 ≤ u ∧ 1 ≤ v)

lemma defend (ok : Allowed x g) (s : ∑ i, x i = 100) (safe : Guard x) : Reply x g := by
  obtain ⟨e, he⟩ : ∃ e, 10 ≤ x e := by
    by_contra! h
    have l : ∑ i, x i ≤ ∑ _i : Cup, (9 : ℕ) := sum_le_sum fun i _ => Nat.le_of_lt_succ (h i)
    rw [s] at l
    simp [Cup] at l
  obtain ⟨a, b, p, ae, be, pe, ab, ap, bp, ha, hb, hp⟩ := safe e
  let other := (((live x).erase e).erase a).erase b
  have mem : p ∈ other := by simp [other, pe, ap.symm, bp.symm, live_iff]; omega
  obtain ⟨c, cm, max⟩ := exists_max_image other g ⟨p, mem⟩
  simp only [other, mem_erase] at cm
  obtain ⟨cb, ca, ce, cl⟩ := cm
  have ac := ca.symm
  have bc := cb.symm
  have hc := live_iff.mp cl
  have al : a ∈ live x := live_iff.mpr (by omega)
  have bl : b ∈ live x := live_iff.mpr (by omega)
  have el : e ∈ live x := live_iff.mpr (by omega)
  have play {i j} (hi : i ∈ live x) (hj : j ∈ live x) (ne : i ≠ j)
      (alloc : Enough (g (Equiv.swap i j a)) (g (Equiv.swap i j b)) (g (Equiv.swap i j c))) :
      Reply x g := by
    refine ⟨_, hi, _, hj, ne, ?_⟩
    rcases alloc with h | ⟨h, h' | h'⟩ | h
    · apply guard_of ce ae be ca cb ab <;> unfold after <;> omega
    · apply guard_of ae ce be ac ab cb <;> unfold after <;> omega
    · apply guard_of be ae ce ab.symm bc ac <;> unfold after <;> omega
    · apply guard_of ae be ce ab ac bc <;> unfold after <;> omega
  have ea : e ≠ a := ae.symm
  have eb : e ≠ b := be.symm
  have ba : b ≠ a := ab.symm
  by_cases large : 3 ≤ g c
  · apply play el al ea
    rw [Equiv.swap_apply_of_ne_of_ne ce ca]
    exact Or.inl large
  by_cases bigA : 3 ≤ g a
  · apply play al cl ac
    rw [Equiv.swap_apply_right]
    exact Or.inl bigA
  by_cases bigB : 3 ≤ g b
  · apply play bl cl bc
    rw [Equiv.swap_apply_right]
    exact Or.inl bigB
  by_cases bigE : 3 ≤ g e
  · apply play el cl ce.symm
    rw [Equiv.swap_apply_right]
    exact Or.inl bigE
  by_cases two : g c = 2
  · by_cases bpos : 1 ≤ g b
    · apply play al bl ab
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne ca cb]
      exact .inr (.inl ⟨two.ge, Or.inl bpos⟩)
    by_cases apos : 1 ≤ g a
    · apply play el bl eb
      rw [Equiv.swap_apply_of_ne_of_ne ae ab, Equiv.swap_apply_of_ne_of_ne ce cb]
      exact .inr (.inl ⟨two.ge, Or.inl apos⟩)
    obtain ⟨q, hq, qa, _, qc, pos⟩ := donor ok safe al bl cl ab ac bc (by omega)
    apply play al hq qa.symm
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne ca qc.symm]
    exact .inr (.inl ⟨two.ge, Or.inl pos⟩)
  have bound : 4 ≤ g e + g a + g b + g c := by
    apply reserve ok el al bl cl ae be ce ab ac bc
    intro z hz ze za zb _
    have := max z (by simp [other, hz, ze, za, zb])
    omega
  by_cases one : g c = 1
  · by_cases a0 : g a = 0
    · apply play el al ea
      rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne be ba,
        Equiv.swap_apply_of_ne_of_ne ce ca]
      unfold Enough
      omega
    by_cases b0 : g b = 0
    · apply play el bl eb
      rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne ae ab,
        Equiv.swap_apply_of_ne_of_ne ce cb]
      unfold Enough
      omega
    apply play al bl ab
    rw [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne ca cb]
    unfold Enough
    omega
  by_cases e0 : g e = 0
  · apply play bl cl bc
    rw [Equiv.swap_apply_of_ne_of_ne ab ac, Equiv.swap_apply_right]
    unfold Enough
    omega
  apply play el cl ce.symm
  rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne ae ac,
    Equiv.swap_apply_of_ne_of_ne be bc]
  unfold Enough
  omega

lemma at_most_six {d} (h : Forces d x) (s : ∑ i, x i = 100) (safe : Guard x) : d ≤ 6 := by
  induction h with
  | done enough => have := guard_four safe; omega
  | play ok _ _ ih =>
    obtain ⟨i, hi, j, hj, ne, next⟩ := defend ok s safe
    exact ih i hi j hj ne (report_total (total ok s)) (guard_report next)

public theorem solution : IsGreatest {d | Forces d (fun _ => 10)} 6 := by
  have total₀ : ∑ _i : Cup, (10 : ℕ) = 100 := by simp [Cup]
  constructor
  · exact force_six (a := 0) (b := 1) total₀ (by simp [live]) (by simp [live]) (by decide)
  · intro d hd
    apply at_most_six hd total₀
    apply guard_of (e := 0) (a := 1) (b := 2) (c := 3) <;> decide

end Bariz.Turkey.Revenge2023.P5
