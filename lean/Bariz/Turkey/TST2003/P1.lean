module

public import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card

/-!
# Turkey Team Selection Test 2003, Problem 1

[Problem on AoPS](https://artofproblemsolving.com/community/c6h528536p3007211)

## Restatement

Consider all quadruples $(a,b,c,d)$ with entries from $\{1,2,3,4\}$,
except $(1,1,1,1)$. In a list containing each of these $255$ quadruples
exactly once, consecutive terms must differ by $1$ in exactly one
coordinate. If $c_1=d_1=1$, find all possible pairs $(a_1,b_1)$.

## Solution

**Answer.** All pairs with $a_1+b_1$ odd.

The parity of the sum of the coordinates changes at every step.
Before deleting $(1,1,1,1)$ there are equally many sums of each parity,
as we can interchange $1,2$ and $3,4$ in the first coordinate.
Thus $128$ sums are odd and $127$ even, so we must start with an odd sum.

For the converse, by interchanging the first two coordinates we may
suppose that $a_1$ is odd. Write $ab$ for the pair $(a,b)$.
In the plane $cd=11$, the following four paths end at $21$ and
cover all allowable starting pairs.
$$
\begin{aligned}
12\,22\,32\,33\,23\,13\,14\,24\,34\,44\,43\,42\,41\,31\,21\\
32\,31\,41\,42\,43\,44\,34\,33\,23\,24\,14\,13\,12\,22\,21\\
14\,13\,12\,22\,32\,33\,23\,24\,34\,44\,43\,42\,41\,31\,21\\
34\,44\,43\,42\,41\,31\,32\,33\,23\,24\,14\,13\,12\,22\,21
\end{aligned}
$$
Now use the path
$$
21\,31\,41\,42\,32\,22\,23\,33\,43\,44\,34\,24\,14\,13\,12\,11
$$
through a full plane. Visit the remaining $cd$ planes in this order,
omitting the final $11$. Within each plane traverse the full path in
$ab$, alternately forwards and backwards. At each transition the pair
$ab$ stays fixed, so this completes a valid list. $\square$

## Formalization

All coordinates and positions are indexed from zero. Since the list
has $255$ distinct entries avoiding the origin, it uses every allowable
quadruple.
-/

namespace Bariz.Turkey.TST2003.P1

open Finset

public abbrev Plane := Fin 4 × Fin 4
public abbrev Vertex := Plane × Plane

@[expose] public def origin : Plane := (0, 0)

@[expose] public def delta (x y : Fin 4) := x.val - y.val + (y.val - x.val)

@[expose] public def gap (p q : Plane) := delta p.1 q.1 + delta p.2 q.2

@[expose] public def Step (v w : Vertex) := gap v.1 w.1 + gap v.2 w.2 = 1

public structure Tour (f : ℕ → Vertex) : Prop where
  avoid : ∀ i < 255, f i ≠ (origin, origin)
  unique : ∀ i < 255, ∀ j < 255, f i = f j → i = j
  step : ∀ i < 254, Step (f i) (f (i + 1))

@[expose] public def Possible (p : Plane) :=
  ∃ f, Tour f ∧ f 0 = (p, origin)

private def Path (f : ℕ → Plane) (n : ℕ) : Prop :=
  (∀ i j : Fin n, f i.val = f j.val → i = j) ∧
  (∀ i : Fin (n - 1), gap (f i.val) (f (i.val + 1)) = 1)

private def First (f : ℕ → Plane) (p : Plane) : Prop :=
  Path f 15 ∧ (∀ i : Fin 15, f i.val ≠ origin) ∧ f 0 = p ∧ f 14 = (1, 0)

private def full : ℕ → Plane
  | 0 => (1, 0)
  | 1 => (2, 0)
  | 2 => (3, 0)
  | 3 => (3, 1)
  | 4 => (2, 1)
  | 5 => (1, 1)
  | 6 => (1, 2)
  | 7 => (2, 2)
  | 8 => (3, 2)
  | 9 => (3, 3)
  | 10 => (2, 3)
  | 11 => (1, 3)
  | 12 => (0, 3)
  | 13 => (0, 2)
  | 14 => (0, 1)
  | 15 => (0, 0)
  | _ => origin

private def start0 : ℕ → Plane
  | 0 => (0, 1)
  | 1 => (1, 1)
  | 2 => (2, 1)
  | 3 => (2, 2)
  | 4 => (1, 2)
  | 5 => (0, 2)
  | 6 => (0, 3)
  | 7 => (1, 3)
  | 8 => (2, 3)
  | 9 => (3, 3)
  | 10 => (3, 2)
  | 11 => (3, 1)
  | 12 => (3, 0)
  | 13 => (2, 0)
  | 14 => (1, 0)
  | _ => origin

private def start1 : ℕ → Plane
  | 0 => (2, 1)
  | 1 => (2, 0)
  | 2 => (3, 0)
  | 3 => (3, 1)
  | 4 => (3, 2)
  | 5 => (3, 3)
  | 6 => (2, 3)
  | 7 => (2, 2)
  | 8 => (1, 2)
  | 9 => (1, 3)
  | 10 => (0, 3)
  | 11 => (0, 2)
  | 12 => (0, 1)
  | 13 => (1, 1)
  | 14 => (1, 0)
  | _ => origin

private def start2 : ℕ → Plane
  | 0 => (0, 3)
  | 1 => (0, 2)
  | 2 => (0, 1)
  | 3 => (1, 1)
  | 4 => (2, 1)
  | 5 => (2, 2)
  | 6 => (1, 2)
  | 7 => (1, 3)
  | 8 => (2, 3)
  | 9 => (3, 3)
  | 10 => (3, 2)
  | 11 => (3, 1)
  | 12 => (3, 0)
  | 13 => (2, 0)
  | 14 => (1, 0)
  | _ => origin

private def start3 : ℕ → Plane
  | 0 => (2, 3)
  | 1 => (3, 3)
  | 2 => (3, 2)
  | 3 => (3, 1)
  | 4 => (3, 0)
  | 5 => (2, 0)
  | 6 => (2, 1)
  | 7 => (2, 2)
  | 8 => (1, 2)
  | 9 => (1, 3)
  | 10 => (0, 3)
  | 11 => (0, 2)
  | 12 => (0, 1)
  | 13 => (1, 1)
  | 14 => (1, 0)
  | _ => origin

private lemma full_path : Path full 16 := by
  unfold Path
  decide

private lemma good0 : First start0 (0, 1) := by
  unfold First Path
  decide

private lemma good1 : First start1 (2, 1) := by
  unfold First Path
  decide

private lemma good2 : First start2 (0, 3) := by
  unfold First Path
  decide

private lemma good3 : First start3 (2, 3) := by
  unfold First Path
  decide

private lemma Path.inj {f : ℕ → Plane} {n i j : ℕ} (p : Path f n)
    (hi : i < n) (hj : j < n) (e : f i = f j) : i = j :=
  congrArg Fin.val (p.1 ⟨i, hi⟩ ⟨j, hj⟩ e)

private lemma Path.next {f : ℕ → Plane} {n i : ℕ} (p : Path f n)
    (hi : i + 1 < n) : gap (f i) (f (i + 1)) = 1 :=
  p.2 ⟨i, by omega⟩

private lemma gap_symm (p q : Plane) : gap p q = gap q p := by
  unfold gap delta
  omega

private lemma gap_zero (p : Plane) : gap p p = 0 := by simp [gap, delta]

private def snake (i : ℕ) :=
  if i / 16 % 2 = 0 then i % 16 else 15 - i % 16

private lemma snake_lt (i : ℕ) : snake i < 16 := by unfold snake; split <;> omega

private def rest (i : ℕ) := (full (snake i), full (i / 16))

private lemma rest_inj {i j : ℕ} (hi : i < 240) (hj : j < 240) (e : rest i = rest j) :
    i = j := by
  have one := full_path.inj (snake_lt i) (snake_lt j) (congrArg Prod.fst e)
  have two := full_path.inj (i := i / 16) (j := j / 16) (by omega) (by omega)
    (congrArg Prod.snd e)
  unfold snake at one
  split_ifs at one <;> omega

private lemma rest_plane {i : ℕ} (hi : i < 240) : (rest i).2 ≠ origin := by
  intro e
  have := full_path.inj (i := i / 16) (j := 15) (by omega) (by decide) e
  omega

private lemma rest_step {i : ℕ} (hi : i < 239) : Step (rest i) (rest (i + 1)) := by
  dsimp [Step, rest]
  have := snake_lt i
  have := snake_lt (i + 1)
  by_cases same : (i + 1) / 16 = i / 16
  · rw [same, gap_zero, add_zero]
    by_cases even : i / 16 % 2 = 0
    · have e : snake (i + 1) = snake i + 1 := by unfold snake; rw [same]; simp [even]; omega
      rw [e]
      exact full_path.next (by omega)
    · have e : snake i = snake (i + 1) + 1 := by unfold snake; rw [same]; simp [even]; omega
      rw [gap_symm, e]
      exact full_path.next (by omega)
  · have eq : snake (i + 1) = snake i := by unfold snake; split_ifs <;> omega
    rw [eq, gap_zero, zero_add, show (i + 1) / 16 = i / 16 + 1 by omega]
    exact full_path.next (by omega)

private def join (f : ℕ → Plane) (i : ℕ) : Vertex :=
  if i < 15 then (f i, origin) else rest (i - 15)

private lemma build {f : ℕ → Plane} {p : Plane} (h : First f p) : Possible p := by
  refine ⟨join f, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i hi
    unfold join
    split
    · exact fun e => h.2.1 ⟨i, by omega⟩ (congrArg Prod.fst e)
    · exact fun e => rest_plane (i := i - 15) (by omega) (congrArg Prod.snd e)
  · intro i hi j hj e
    unfold join at e
    split_ifs at e
    · exact h.1.inj (by omega) (by omega) (congrArg Prod.fst e)
    · exact (rest_plane (i := j - 15) (by omega) (congrArg Prod.snd e.symm)).elim
    · exact (rest_plane (i := i - 15) (by omega) (congrArg Prod.snd e)).elim
    · have := rest_inj (i := i - 15) (j := j - 15) (by omega) (by omega) e
      omega
  · intro i hi
    unfold join
    split_ifs
    · dsimp [Step]
      rw [gap_zero, add_zero]
      exact h.1.next (by omega)
    · have e : i = 14 := by omega
      subst i
      rw [h.2.2.2]
      unfold Step
      decide
    · omega
    · rw [show i + 1 - 15 = i - 15 + 1 by omega]
      exact rest_step (by omega)
  · exact congrArg (fun u => (u, origin)) h.2.2.1

private lemma swap {p : Plane} (h : Possible p.swap) : Possible p := by
  obtain ⟨f, hf, start⟩ := h
  refine ⟨fun i => ((f i).1.swap, (f i).2), ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i hi e
    exact hf.avoid i hi (congrArg (fun v : Vertex => (v.1.swap, v.2)) e)
  · intro i hi j hj e
    exact hf.unique i hi j hj (congrArg (fun v : Vertex => (v.1.swap, v.2)) e)
  · intro i hi
    have e := hf.step i hi
    dsimp [Step, gap] at e ⊢
    omega
  · dsimp
    rw [start]
    rfl

private lemma odd_start (p : Plane) (hp : (p.1.val + p.2.val) % 2 = 1)
    (even : p.1.val % 2 = 0) : Possible p := by
  have cases : p = (0, 1) ∨ p = (2, 1) ∨ p = (0, 3) ∨ p = (2, 3) := by
    revert p
    decide
  rcases cases with rfl | rfl | rfl | rfl
  · exact build good0
  · exact build good1
  · exact build good2
  · exact build good3


private def total (v : Vertex) : ℕ :=
  v.1.1.val + v.1.2.val + v.2.1.val + v.2.2.val

private lemma flip {x y : Vertex} (adj : Step x y) :
    (total y + total x) % 2 = 1 := by
  have parity (i j : Fin 4) : (i.val + j.val) % 2 = delta i j % 2 := by
    unfold delta
    omega
  have := parity x.1.1 y.1.1
  have := parity x.1.2 y.1.2
  have := parity x.2.1 y.2.1
  have := parity x.2.2 y.2.2
  unfold Step gap at adj
  unfold total
  omega

/-- Among vertices of even parity the first coordinate is determined
by its quotient on division by two and the other three coordinates. -/
private def compress (v : Vertex) : Fin 2 × Fin 4 × Plane :=
  (⟨v.1.1.val / 2, by omega⟩, v.1.2, v.2)

private lemma comp_inj {v w : Vertex} (h : total v % 2 = 0) (k : total w % 2 = 0)
    (eq : compress v = compress w) : v = w := by
  obtain ⟨⟨a, b⟩, c⟩ := v
  obtain ⟨⟨d, e⟩, f⟩ := w
  simp only [compress, Prod.mk.injEq] at eq
  obtain ⟨eq, rfl, rfl⟩ := eq
  dsimp [total] at h k
  have div := congrArg Fin.val eq
  dsimp at div
  have : a = d := by omega
  rw [this]

private lemma necessary {p : Plane} (h : Possible p) : (p.1.val + p.2.val) % 2 = 1 := by
  obtain ⟨f, hf, start⟩ := h
  by_contra bad
  have parity (i : ℕ) (hi : i < 255) : total (f i) % 2 = i % 2 := by
    induction i with
    | zero =>
      rw [start]
      dsimp [total, origin]
      omega
    | succ i ih =>
      have := ih (by omega)
      have := flip (hf.step i (by omega))
      omega
  let g := fun j : Fin 128 => compress (f (2 * j.val))
  have even (j : Fin 128) : total (f (2 * j.val)) % 2 = 0 := by
    rw [parity _ (by omega)]
    omega
  have inj : Function.Injective g := by
    intro i j eq
    have same := comp_inj (even i) (even j) eq
    have := hf.unique _ (by omega) _ (by omega) same
    omega
  have miss : compress (origin, origin) ∉ univ.image g := by
    intro mem
    obtain ⟨i, _, eq⟩ := mem_image.mp mem
    exact hf.avoid _ (by omega) (comp_inj (even i) (by decide) eq)
  have lt := card_lt_univ_of_notMem miss
  rw [card_image_of_injective _ inj] at lt
  simp [Plane] at lt

public theorem solution (p : Plane) : Possible p ↔ (p.1.val + p.2.val) % 2 = 1 := by
  refine ⟨necessary, ?_⟩
  intro odd
  by_cases even : p.1.val % 2 = 0
  · exact odd_start p odd even
  apply swap
  apply odd_start <;> dsimp <;> omega


end Bariz.Turkey.TST2003.P1
