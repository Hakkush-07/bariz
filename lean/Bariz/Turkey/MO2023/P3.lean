module

public import Mathlib.Order.Bounds.Defs
import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.IntervalCases

/-!
# Turkey Mathematical Olympiad 2023, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h3221907p29483137)

## Restatement

Call a nine-digit number balanced if it contains each of the digits $1$ to $9$.
Write the balanced numbers in increasing order, one after another, to obtain
a sequence $S$. Find the least positive integer $k$ such that no two strings
of $k$ consecutive digits starting at different positions in $S$ are equal.

## Solution

**Answer.** $17$.

Call each balanced number a block. We first make an observation about two
consecutive blocks $X,Y$ of length $n$.

**Claim.** If their first $j<n$ digits form the same set, these digits agree
in order as well.

*Proof.* Suppose the first difference is at a position in the prefix, with
digits $x<y$. The remaining digits of $X$ are decreasing, and those of $Y$
are increasing. Otherwise a swap in the corresponding tail gives a block
strictly between $X$ and $Y$.

Now $y$ occurs later in the prefix of $X$ and $x$ occurs later in the prefix
of $Y$. Take any digit $d$ outside the prefix. Then $x<d<y$, so swapping
$x$ and $d$ in $X$ again gives an intermediate block, a contradiction.
$\square$

In particular, consecutive blocks have different last digits, by taking $j=n-1$.

Each string of length $2n-1$ contains exactly one entire block. If two equal
strings contain it at the same offset, they start at the same place since
blocks do not repeat. Otherwise, let $E$ be the earlier aligned block and $A$
the one starting $j$ places later in the other string. Let $F$ follow $E$ and
let $B$ precede $A$.

The block $A$ consists of the last $n-j$ digits of $E$ and the first $j$ of
$F$. Thus the first $j$ digits of $E,F$ form the same set. By the claim their
$j$th digits agree. But these digits are precisely the last digits of $B,A$,
a contradiction.

Finally, the consecutive blocks $123456789,123456798$ and the consecutive
blocks $234567891,234567918$ both contain the string $2345678912345679$
across their boundary. Thus even $16$ digits do not suffice. $\square$
-/

namespace Bariz.Turkey.MO2023.P3

/-- Only the first n entries are used. Positions and digits start at zero. -/
public abbrev Word := ℕ → ℕ

public structure Balanced (n : ℕ) (X : Word) : Prop where
  digit : ∀ i < n, X i < n
  inj : ∀ i < n, ∀ j < n, X i = X j → i = j
  onto : ∀ d < n, ∃ i < n, X i = d

@[expose] public def Before (n : ℕ) (X Y : Word) : Prop :=
  ∃ p < n, X p < Y p ∧ ∀ i < p, X i = Y i

@[expose] public def block (S : Word) (n a : ℕ) : Word := fun i => S (a * n + i)

/-- The first N blocks of S are precisely all the balanced words, in order. -/
public structure Listing (n N : ℕ) (S : Word) : Prop where
  valid : ∀ a < N, Balanced n (block S n a)
  ordered : ∀ a < N, ∀ b < N, a < b → Before n (block S n a) (block S n b)
  all : ∀ X, Balanced n X → ∃ a < N, ∀ i < n, block S n a i = X i

@[expose] public def UniqueWindows (S : Word) (length k : ℕ) : Prop :=
  ∀ s t, s + k ≤ length → t + k ≤ length → (∀ i < k, S (s + i) = S (t + i)) → s = t

variable {X Y Z S : Word} {n N p j a b : ℕ}

structure Next (n : ℕ) (X Y : Word) : Prop where
  left : Balanced n X
  right : Balanced n Y
  lt : Before n X Y
  gap : ∀ Z, Balanced n Z → Before n X Z → Before n Z Y → False

lemma Balanced.swap (h : Balanced n X) (hp : p < n) (hj : j < n) :
    Balanced n (X ∘ Equiv.swap p j) := by
  have lt (i) (hi : i < n) : Equiv.swap p j i < n := by
    by_cases hm : i = p
    · simpa [hm]
    by_cases hk : i = j
    · simpa [hk]
    rwa [Equiv.swap_apply_of_ne_of_ne hm hk]
  refine ⟨fun i hi => h.digit _ (lt i hi), ?_, ?_⟩
  · intro i hi k hk eq
    exact (Equiv.swap p j).injective (h.inj _ (lt i hi) _ (lt k hk) eq)
  · intro d hd
    obtain ⟨i, hi, eq⟩ := h.onto d hd
    exact ⟨_, lt i hi, by simpa using eq⟩

lemma fixed (X : Word) (hp : p < j) {i : ℕ} (hi : i < p) :
    (X ∘ Equiv.swap p j) i = X i := by
  simp [Equiv.swap_apply_of_ne_of_ne hi.ne (hi.trans hp).ne]

lemma Next.prefix (h : Next n X Y) (hj : j < n)
    (same : ∀ d < n, (∃ i < j, X i = d) ↔ (∃ i < j, Y i = d)) :
    ∀ i < j, X i = Y i := by
  obtain ⟨p, hp, lt, eq⟩ := h.lt
  by_cases early : p < j
  · exfalso
    obtain ⟨k, hk, hy⟩ := (same _ (h.right.digit _ hp)).mpr ⟨p, early, rfl⟩
    obtain ⟨l, hl, hx⟩ := (same _ (h.left.digit _ hp)).mp ⟨p, early, rfl⟩
    have pk : p < k := by
      rcases lt_trichotomy p k with e | e | e
      · exact e
      · rw [← e] at hy; omega
      · exact (e.ne (h.right.inj _ (hk.trans hj) _ hp ((eq k e).symm.trans hy))).elim
    have pl : p < l := by
      rcases lt_trichotomy p l with e | e | e
      · exact e
      · rw [← e] at hx; omega
      · exact (e.ne (h.left.inj _ (hl.trans hj) _ hp ((eq l e).trans hx))).elim
    -- Take d to be the first digit after the prefix of X.
    obtain ⟨r, hr, hd⟩ := h.right.onto _ (h.left.digit j hj)
    have jr : j ≤ r := by
      by_contra! e
      obtain ⟨i, hi, he⟩ := (same _ (h.left.digit j hj)).mpr ⟨r, e, hd⟩
      exact hi.ne (h.left.inj _ (hi.trans hj) _ hj he)
    have low : X p < X j := by
      by_contra! le
      have ne := mt (h.right.inj l (hl.trans hj) r hr) (by omega)
      apply h.gap _ (h.right.swap (hl.trans hj) hr)
      · refine ⟨p, hp, ?_, fun i hi => (eq i hi).trans (fixed Y (show l < r by omega)
          (hi.trans pl)).symm⟩
        rw [fixed Y (show l < r by omega) pl]
        exact lt
      · exact ⟨l, hl.trans hj, by simp; omega, fun _ hi => fixed Y (show l < r by omega) hi⟩
    have high : X j < Y p := by
      by_contra! le
      have ne := mt (h.left.inj k (hk.trans hj) j hj) hk.ne
      apply h.gap _ (h.left.swap (hk.trans hj) hj)
      · exact ⟨k, hk.trans hj, by simp; omega, fun _ hi => (fixed X hk hi).symm⟩
      · refine ⟨p, hp, ?_, fun i hi => (fixed X hk (hi.trans pk)).trans (eq i hi)⟩
        rw [fixed X hk pk]
        exact lt
    apply h.gap _ (h.left.swap hp hj)
    · exact ⟨p, hp, by simpa using low, fun _ hi => (fixed X early hi).symm⟩
    · exact ⟨p, hp, by simpa using high, fun i hi => (fixed X early hi).trans (eq i hi)⟩
  · exact fun i hi => eq i (by omega)

lemma Next.last_ne (h : Next n X Y) : X (n - 1) ≠ Y (n - 1) := by
  intro last
  obtain ⟨p, hp, lt, _⟩ := h.lt
  have eq := h.prefix (show n - 1 < n by omega) (by
    intro d hd
    constructor
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨k, hk, eq⟩ := h.right.onto _ hd
      refine ⟨k, ?_, eq⟩
      by_contra! ge
      have ek : k = n - 1 := by omega
      rw [ek, ← last] at eq
      exact hi.ne (h.left.inj i (by omega) _ (by omega) eq.symm)
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨k, hk, eq⟩ := h.left.onto _ hd
      refine ⟨k, ?_, eq⟩
      by_contra! ge
      have ek : k = n - 1 := by omega
      rw [ek, last] at eq
      exact hi.ne (h.right.inj i (by omega) _ (by omega) eq.symm))
  by_cases e : p = n - 1
  · exact lt.ne (e ▸ last)
  · exact lt.ne (eq p (by omega))

/-- An entire balanced block straddles the boundary between X and Y. -/
lemma overlap (h : Next n X Y) (hz : Balanced n Z) (hj : j < n)
    (first : ∀ i < n - j, Z i = X (j + i)) (last : ∀ i < j, Z (n - j + i) = Y i) :
    ∀ i < j, X i = Y i := by
  apply h.prefix hj
  intro d hd
  constructor
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨k, hk, he⟩ := hz.onto _ hd
    by_cases lt : k < n - j
    · rw [first k lt] at he
      have := h.left.inj _ (by omega) _ (by omega) he
      omega
    · refine ⟨k - (n - j), by omega, ?_⟩
      rw [← last _ (by omega), show n - j + (k - (n - j)) = k by omega, he]
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨k, hk, he⟩ := h.left.onto _ hd
    refine ⟨k, ?_, he⟩
    by_contra! ge
    have eq := first (k - j) (by omega)
    rw [show j + (k - j) = k by omega, he, ← last i hi] at eq
    have := hz.inj _ (by omega) _ (by omega) eq
    omega

lemma index_lt (h : Listing n N S) (ha : a < N) (hb : b < N)
    (l : ∀ i < n, block S n a i = X i) (r : ∀ i < n, block S n b i = Y i)
    (lt : Before n X Y) : a < b := by
  obtain ⟨p, hp, e, same⟩ := lt
  rw [← l p hp, ← r p hp] at e
  rcases lt_trichotomy a b with ab | ab | ab
  · exact ab
  · subst b; omega
  obtain ⟨q, hq, f, prev⟩ := h.ordered b hb a ha ab
  rcases lt_trichotomy p q with pq | pq | pq
  · exact (e.ne (prev p pq).symm).elim
  · subst q; omega
  · rw [l q hq, r q hq, same q pq] at f
    omega

lemma adjacent (h : Listing n N S) (ha : a + 1 < N) :
    Next n (block S n a) (block S n (a + 1)) where
  left := h.valid a (by omega)
  right := h.valid _ ha
  lt := h.ordered a (by omega) _ ha (by omega)
  gap Z hz l r := by
    obtain ⟨b, hb, he⟩ := h.all Z hz
    have := index_lt h (a := a) (by omega) hb (fun _ _ => rfl) he l
    have := index_lt h hb ha he (fun _ _ => rfl) r
    omega

lemma shift_impossible (h : Listing n N S) {s t l r : ℕ}
    (hs : s + (n + n - 1) ≤ N * n) (hb : b < N)
    (ea : s + l = a * n) (eb : t + r = b * n) (lr : l < r) (hr : r < n)
    (agree : ∀ i < n + n - 1, S (s + i) = S (t + i)) : False := by
  have after : a + 1 < N := by
    refine Nat.lt_of_mul_lt_mul_right (show (a + 1) * n < N * n from ?_)
    rw [Nat.add_mul, one_mul]
    omega
  have before : 0 < b := by
    by_contra! e
    rw [show b = 0 by omega, zero_mul] at eb
    omega
  let j := r - l
  have hj : j < n := by unfold j; omega
  have pos : 0 < j := by unfold j; omega
  have d : l + j = r := by unfold j; omega
  have eq := overlap (adjacent h after) (h.valid b hb) hj (by
    intro i hi
    unfold block
    convert (agree (r + i) (by omega)).symm using 2 <;> omega) (by
    intro i hi
    unfold block
    rw [Nat.add_mul, one_mul]
    convert (agree (r + (n - j + i)) (by omega)).symm using 2 <;> omega)
  have ends := eq (j - 1) (by omega)
  have e₁ := agree (r - 1) (by omega)
  have e₂ := agree (r + (n - 1)) (by omega)
  have prev := (adjacent (a := b - 1) h (by omega)).last_ne
  rw [Nat.sub_add_cancel before] at prev
  unfold block at prev ends
  rw [Nat.add_mul, one_mul] at ends
  have mul : (b - 1) * n + n = b * n := by
    simpa only [Nat.add_mul, one_mul] using
      (show (b - 1 + 1) * n = b * n by rw [Nat.sub_add_cancel before])
  apply prev
  calc
    _ = S (t + (r - 1)) := by congr 1; omega
    _ = S (a * n + (j - 1)) := by rw [← e₁]; congr 1; omega
    _ = S (a * n + n + (j - 1)) := ends
    _ = S (t + (r + (n - 1))) := by rw [← e₂]; congr 1; omega
    _ = _ := by congr 1; omega

lemma alignment (hn : 0 < n) {s : ℕ} (hs : s + (n + n - 1) ≤ N * n) :
    ∃ a < N, ∃ l < n, s + l = a * n := by
  let a := (s + n - 1) / n
  have h : a * n + (s + n - 1) % n = s + n - 1 := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod _ _
  have hr := Nat.mod_lt (s + n - 1) hn
  refine ⟨a, ?_, a * n - s, by omega, by omega⟩
  exact Nat.lt_of_mul_lt_mul_right (show a * n < N * n by omega)

public theorem unique_windows (hn : 0 < n) (h : Listing n N S) :
    UniqueWindows S (N * n) (n + n - 1) := by
  intro s t hs ht agree
  obtain ⟨a, ha, l, hl, ea⟩ := alignment hn hs
  obtain ⟨b, hb, r, hr, eb⟩ := alignment hn ht
  rcases lt_trichotomy l r with lr | lr | lr
  · exact (shift_impossible h hs hb ea eb lr hr agree).elim
  · subst r
    have eq (i) (hi : i < n) : block S n a i = block S n b i := by
      unfold block
      rw [← ea, ← eb, Nat.add_assoc, Nat.add_assoc]
      exact agree (l + i) (by omega)
    rcases lt_trichotomy a b with e | e | e
    · obtain ⟨p, hp, lt, _⟩ := h.ordered _ ha _ hb e
      exact (lt.ne (eq p hp)).elim
    · subst b; omega
    · obtain ⟨p, hp, lt, _⟩ := h.ordered _ hb _ ha e
      exact (lt.ne (eq p hp).symm).elim
  · exact (shift_impossible h ht ha eb ea lr hl (fun i hi => (agree i hi).symm)).elim

/-- The digit replacing the first difference must come from strictly later. -/
lemma later (x : Balanced n X) (y : Balanced n Y) (hp : p < n)
    (ne : X p ≠ Y p) (same : ∀ i < p, X i = Y i) :
    ∃ i < n, p < i ∧ X i = Y p := by
  obtain ⟨i, hi, e⟩ := x.onto _ (y.digit p hp)
  refine ⟨i, hi, ?_, e⟩
  rcases lt_trichotomy p i with h | h | h
  · exact h
  · subst i; contradiction
  · exact (h.ne (y.inj _ hi _ hp ((same i h).symm.trans e))).elim

/-- A local certificate that two blocks are consecutive. -/
lemma successive (x : Balanced n X) (y : Balanced n Y) (hp : p < n)
    (same : ∀ i < p, X i = Y i) (step : Y p = X p + 1)
    (down : ∀ i < n, ∀ k < n, p < i → i < k → X k < X i)
    (up : ∀ i < n, ∀ k < n, p < i → i < k → Y i < Y k) : Next n X Y := by
  refine ⟨x, y, ⟨p, hp, by omega, same⟩, ?_⟩
  rintro Z z ⟨q, hq, lt, l⟩ ⟨r, hr, gt, g⟩
  obtain ⟨i, hi, qi, e⟩ := later x z hq lt.ne l
  obtain ⟨k, hk, rk, f⟩ := later y z hr gt.ne.symm (fun i h => (g i h).symm)
  have qp : q ≤ p := by
    by_contra! h
    have := down q hq i hi h qi
    omega
  have rp : r ≤ p := by
    by_contra! h
    have := up r hr k hk h rk
    omega
  rcases lt_trichotomy q r with h | h | h
  · exact lt.ne ((same q (by omega)).trans (g q h).symm)
  · subst r
    rcases qp.eq_or_lt with he | he
    · subst q; omega
    · have := same q he
      omega
  · exact gt.ne ((l r h).symm.trans (same r (by omega)))

lemma appears (h : Listing n N S) (pair : Next n X Y) :
    ∃ a, a + 1 < N ∧ (∀ i < n, block S n a i = X i) ∧
      ∀ i < n, block S n (a + 1) i = Y i := by
  obtain ⟨a, ha, l⟩ := h.all X pair.left
  obtain ⟨b, hb, r⟩ := h.all Y pair.right
  have lt := index_lt h ha hb l r pair.lt
  suffices b = a + 1 by subst b; exact ⟨a, hb, l, r⟩
  by_contra! ne
  have next : a + 1 < b := by omega
  have hn := next.trans hb
  apply pair.gap _ (h.valid _ hn)
  · obtain ⟨p, hp, e, d⟩ := h.ordered _ ha _ hn (by omega)
    rw [l p hp] at e
    exact ⟨p, hp, e, fun i hi => (l i (hi.trans hp)).symm.trans (d i hi)⟩
  · obtain ⟨p, hp, e, d⟩ := h.ordered _ hn _ hb next
    rw [r p hp] at e
    exact ⟨p, hp, e, fun i hi => (d i hi).trans (r i (hi.trans hp))⟩

-- 123456789, 123456798 and 234567891, 234567918, in zero-based notation.
def first : Word := fun i => i
def second : Word := fun i => if i < 7 then i else 15 - i
def third : Word := fun i => (i + 1) % 9
def fourth : Word := fun i =>
  if i < 6 then i + 1 else if i = 7 then 0 else if i = 6 then 8 else 7

lemma pair_one : Next 9 first second := by
  apply successive (p := 7)
  · constructor <;> decide
  · constructor <;> decide
  all_goals decide

lemma pair_two : Next 9 third fourth := by
  apply successive (p := 6)
  · constructor <;> decide
  · constructor <;> decide
  all_goals decide

lemma two_blocks (l : ∀ i < 9, block S 9 a i = X i)
    (r : ∀ i < 9, block S 9 (a + 1) i = Y i) (i : ℕ) (hi : i < 18) :
    S (a * 9 + i) = if i < 9 then X i else Y (i - 9) := by
  split
  · exact l _ (by omega)
  · rw [← r _ (by omega)]
    unfold block
    congr 1
    omega

lemma short_fails (h : Listing 9 N S) {k : ℕ} (hk : k ≤ 16) :
    ¬ UniqueWindows S (N * 9) k := by
  obtain ⟨a, ha, l, r⟩ := appears h pair_one
  obtain ⟨b, hb, u, v⟩ := appears h pair_two
  have repeat16 : ∀ i < 16, (if 1 + i < 9 then first (1 + i) else second (1 + i - 9)) =
      (if i < 9 then third i else fourth (i - 9)) := by decide
  intro uniq
  have eq := uniq (a * 9 + 1) (b * 9) (by omega) (by omega) (by
    intro i hi
    rw [Nat.add_assoc, two_blocks l r _ (by omega), two_blocks u v _ (by omega)]
    exact repeat16 i (by omega))
  omega

public theorem solution (h : Listing 9 N S) :
    IsLeast {k | UniqueWindows S (N * 9) k} 17 := by
  refine ⟨unique_windows (by decide : 0 < 9) h, ?_⟩
  intro k hk
  by_contra! lt
  exact short_fails h (by omega) hk

end Bariz.Turkey.MO2023.P3
