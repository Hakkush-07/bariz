module

public import Mathlib.Data.Int.Basic
public import Mathlib.Order.Bounds.Defs
import Mathlib.Data.Fintype.Fin

/-!
# Turkey JBMO Team Selection Test 2013, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h536621p3082193)

## Restatement

Alice hides a bead in one of $n\ge3$ chests at the vertices of a regular $n$-gon.
At the start of each turn, she may secretly move the bead to a neighbouring chest,
except the one Bob chose on the previous turn. She may also leave it where it is.
Bob then chooses a chest and Alice tells him its distance from the chest containing
the bead.

Bob wins as soon as he can determine the location of the bead at the end of a
turn. For each $n$, find the least number of turns in which he can guarantee a win.

## Solution

**Answer.** Two turns for $n=3,4$ and $n\ge12$, three for $6\le n\le11$.
For $n=5$ there is no winning strategy.

Number the chests cyclically, calling Bob's last choice $0$. Chord length determines
the number of steps along the shorter arc. Any answer that leaves Bob unsure gives
two possible positions $d,-d$ with $0<2d<n$. In particular one turn never suffices.
After Alice's next move the possibilities are
$$
S_d=\{\pm(d-1),\pm d,\pm(d+1)\}\setminus\{0\}
$$
modulo $n$. A choice $q$ distinguishes these positions unless two distinct members
of $S_d$ sum to $2q$ modulo $n$.

For $n\ge12$, the only possible sums are
$$
0,\ \pm1,\ \pm2,\ \pm(2d-1),\ \pm2d,\ \pm(2d+1).
$$
For odd $n$ there are at least $13$ possible values of $2q$ and at most $11$
forbidden ones. For even $n$ there are at least six possible values and at most
five forbidden even ones. Thus Bob wins on his second turn.

For $n=3,4$ we have $d=1$ and Bob chooses $1$. For $n=5$, both $S_1$ and
$S_2$ consist of all four nonzero positions. There are just three possible
answers, so Alice can always keep Bob in doubt.

Finally let $6\le n\le11$. The first answer may be $d=2$. For each $q$, the
table gives a distance $e$ for which both $q-e$ and $q+e$ are still possible.
By symmetry we need only $0\le q\le n/2$.
$$
\begin{array}{c|cccccc}
n\backslash q&0&1&2&3&4&5\\ \hline
6&2&2&1&1&&\\
7&2&2&1&1&&\\
8&2&2&1&2&2&\\
9&2&2&1&4&2&\\
10&2&2&1&4&3&2\\
11&2&2&1&5&5&3
\end{array}
$$
Hence two turns cannot suffice. Conversely, whatever $d$ is, Bob chooses $2$.
Checking $2-e,2+e$ in $S_d$ shows that the only ambiguous answers are
$e=1$ and, for $n\ge7$, $e=\lfloor(n-1)/2\rfloor$. Numbering again from
Bob's latest choice, he distinguishes the remaining positions by choosing
$1$ in the first case and $2$ in the second. $\square$

## Formalization

We record only ambiguous answers. After renumbering, the latest distance
determines all possible positions. Each new ambiguity must be possible from
both sides of the new query, though the previous positions may differ.
-/

namespace Bariz.Turkey.JTST2013.P3

/-- An unambiguous answer ends play. The other answers give two distinct positions. -/
@[expose] public def Pair (n d : ℤ) : Prop := 0 < d ∧ 2 * d < n

/-- A legal destination, represented between 1 and n−1. -/
@[expose] public def Possible (n d x : ℤ) : Prop :=
  0 < x ∧ x < n ∧ (d - 1 ≤ x ∧ x ≤ d + 1 ∨ n - d - 1 ≤ x ∧ x ≤ n - d + 1)

/-- Both positions at distance e from q are possible. Each wraps at most once. -/
@[expose] public def Ambiguous (n d q e : ℤ) : Prop :=
  Pair n e ∧ (Possible n d (q - e) ∨ Possible n d (q - e + n)) ∧
    (Possible n d (q + e) ∨ Possible n d (q + e - n))

/-- Bob's strategy with t queries left after the answer d. -/
@[expose] public def Solve (n : ℤ) : ℕ → ℤ → Prop
  | 0, _ => False
  | t + 1, d => ∃ q, 0 ≤ q ∧ q < n ∧ ∀ e, Ambiguous n d q e → Solve n t e

/-- The first query sets the origin. Every ambiguous first answer must be handled. -/
@[expose] public def Wins (n : ℤ) : ℕ → Prop
  | 0 => False
  | t + 1 => ∀ d, Pair n d → Solve n t d

variable {n d : ℤ}

private lemma now {q : ℤ} (hq : 0 ≤ q) (h : q < n)
    (good : ∀ e, ¬Ambiguous n d q e) : Solve n 1 d :=
  ⟨q, hq, h, fun e he => (good e he).elim⟩

private lemma one (h : 3 ≤ n) (ne : n ≠ 5) : Solve n 1 1 := by
  apply now (q := 1) (by decide) (by omega)
  intro e a
  unfold Ambiguous Possible Pair at a
  omega

/-- The only possible obstructions to a query with 4 ≤ 2q ≤ n−3. -/
private lemma safe (hd : Pair n d) (q : ℤ) (lo : 4 ≤ 2 * q) (hi : 2 * q ≤ n - 3)
    (a : q ≠ d) (b : 2 * q < n - 2 * d - 1 ∨ n - 2 * d + 1 < 2 * q) :
    Solve n 1 d := by
  apply now (q := q) (by omega) (by omega)
  intro e h
  unfold Ambiguous Pair Possible at h
  unfold Pair at hd
  omega

private lemma large (hn : 12 ≤ n) (hd : Pair n d) : Solve n 1 d := by
  by_cases two : d = 2
  · apply safe hd 3 <;> omega
  by_cases far : n - 2 * d < 3 ∨ 5 < n - 2 * d
  · apply safe hd 2 <;> omega
  by_cases five : n - 2 * d = 5
  · by_cases four : d = 4
    · apply safe hd 5 <;> omega
    · apply safe hd 4 <;> omega
  apply safe hd 3 <;> omega

private lemma middle (lo : 6 ≤ n) (hi : n ≤ 11) (hd : Pair n d) : Solve n 2 d := by
  refine ⟨2, by decide, by omega, fun e h => ?_⟩
  by_cases he : e = 1
  · exact he.symm ▸ one (by omega) (by omega)
  have outer : 7 ≤ n ∧ n - 2 ≤ 2 * e := by
    unfold Pair at hd
    unfold Ambiguous Possible Pair at h
    omega
  have pair := h.1
  unfold Pair at pair
  apply now (q := 2) (by decide) (by omega)
  intro f bad
  unfold Ambiguous Possible Pair at bad
  omega

private lemma smallTable (lo : 6 ≤ n) (hi : n ≤ 11) : ¬Solve n 1 2 := by
  rintro ⟨q, hq, qn, good⟩
  have table : ∀ m : Fin 12, 6 ≤ m.val → ∀ j : Fin 11, j.val < m.val →
      ∃ e : Fin 6, Ambiguous m.val 2 j.val e.val := by
    unfold Ambiguous Possible Pair
    decide +kernel
  obtain ⟨e, he⟩ := table ⟨n.toNat, by omega⟩ (by dsimp; omega)
    ⟨q.toNat, by omega⟩ (by dsimp; omega)
  change Ambiguous n.toNat 2 q.toNat e.val at he
  rw [Int.toNat_of_nonneg (by omega : 0 ≤ n), Int.toNat_of_nonneg hq] at he
  exact good e.val he

private lemma pentagon (t : ℕ) (h : Pair 5 d) : ¬Solve 5 t d := by
  induction t generalizing d with
  | zero => exact id
  | succ t ih =>
    rintro ⟨q, hq, qn, good⟩
    have a : ¬Ambiguous 5 d q 1 := fun h => ih h.1 (good 1 h)
    have b : ¬Ambiguous 5 d q 2 := fun h => ih h.1 (good 2 h)
    unfold Ambiguous Possible Pair at a b
    unfold Pair at h
    omega

private lemma atLeast (hn : 3 ≤ n) (t : ℕ) (h : Wins n t) : 2 ≤ t := by
  match t with
  | 0 => exact False.elim h
  | 1 => exact False.elim (h 1 ⟨by decide, by omega⟩)
  | t + 2 => omega

public theorem solution (n : ℤ) (hn : 3 ≤ n) :
    (n = 5 → ∀ t, ¬Wins n t) ∧
    (6 ≤ n ∧ n ≤ 11 → IsLeast {t | Wins n t} 3) ∧
    (n ≤ 4 ∨ 12 ≤ n → IsLeast {t | Wins n t} 2) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl (_ | t) h
    · exact h
    · exact pentagon t (d := 1) ⟨by decide, by decide⟩ (h 1 ⟨by decide, by decide⟩)
  · rintro ⟨lo, hi⟩
    refine ⟨fun _ hd => middle lo hi hd, fun t ht => ?_⟩
    have t2 := atLeast hn t ht
    by_contra! h
    have ht' : t = 2 := by omega
    subst t
    exact smallTable lo hi (ht 2 ⟨by decide, by omega⟩)
  · intro range
    refine ⟨fun d hd => ?_, fun t ht => atLeast hn t ht⟩
    rcases range with h | h
    · unfold Pair at hd
      have : d = 1 := by omega
      exact this.symm ▸ one hn (by omega)
    · exact large h hd

end Bariz.Turkey.JTST2013.P3
