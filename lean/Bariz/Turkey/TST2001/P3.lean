module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Logic.Function.Iterate
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Ring

/-!
# Turkey Team Selection Test 2001, Problem 3

[Problem on AoPS](https://artofproblemsolving.com/community/c6h528289p3004857)

## Restatement

For an integer triple define
$$S(x,y,z)=(xy-xz,yz-yx,zx-zy).$$
Given integers $a,b,c$ with $M=abc>1$, show that there are positive
integers $n_0$ and $k$, with $k\le M$, such that
$$S^{n+k}(a,b,c)\equiv S^n(a,b,c)\pmod M$$
for every $n\ge n_0$. The congruence is coordinatewise and $S^n$ denotes
the $n$-fold iterate of $S$.

## Solution

Each iterate has the form $(au,bv,cw)$ with $u,v,w$ integers, since
each coordinate is multiplied by a difference at every step.
The next triple consists of differences of the three products
$$abuv,\quad bcvw,\quad cawu.$$
Modulo $M$, these products are determined by $uv$ modulo $|c|$,
$vw$ modulo $|a|$, and $wu$ modulo $|b|$, respectively. Hence the triples
after the first step have at most $|c||a||b|=M$ possible residues.
Among the first $M+1$ positive iterates, two are congruent. Applying $S$
preserves congruence, so the gap between their indices gives the desired
period. $\square$
-/

namespace Bariz.Turkey.TST2001.P3

public abbrev Triple := ℤ × ℤ × ℤ

@[expose] public def S (u : Triple) : Triple :=
  (u.1 * u.2.1 - u.2.2 * u.1, u.2.1 * u.2.2 - u.1 * u.2.1,
    u.2.2 * u.1 - u.2.1 * u.2.2)

@[expose] public def Congruent (m : ℤ) (u v : Triple) : Prop :=
  u.1 ≡ v.1 [ZMOD m] ∧ u.2.1 ≡ v.2.1 [ZMOD m] ∧ u.2.2 ≡ v.2.2 [ZMOD m]

private lemma step {m : ℤ} {u v : Triple} (h : Congruent m u v) :
    Congruent m (S u) (S v) := by
  obtain ⟨hx, hy, hz⟩ := h
  exact ⟨(hx.mul hy).sub (hz.mul hx), (hy.mul hz).sub (hx.mul hy),
    (hz.mul hx).sub (hy.mul hz)⟩

private lemma factors (a b c : ℤ) (n : ℕ) :
    let u := S^[n] (a, b, c)
    a ∣ u.1 ∧ b ∣ u.2.1 ∧ c ∣ u.2.2 := by
  induction n with
  | zero => exact ⟨dvd_refl _, dvd_refl _, dvd_refl _⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨hx, hy, hz⟩ := ih
    exact ⟨dvd_sub (dvd_mul_of_dvd_left hx _) (dvd_mul_of_dvd_right hx _),
      dvd_sub (dvd_mul_of_dvd_left hy _) (dvd_mul_of_dvd_right hy _),
      dvd_sub (dvd_mul_of_dvd_left hz _) (dvd_mul_of_dvd_right hz _)⟩

private lemma recover {u v d e : ℤ} (hu : d ∣ u) (hv : d ∣ v)
    (h : ((u / d : ℤ) : ZMod e.natAbs) = (v / d : ℤ)) :
    u ≡ v [ZMOD d * e] := by
  have eq : u / d ≡ v / d [ZMOD e] :=
    Int.modEq_natAbs.mp ((ZMod.intCast_eq_intCast_iff ..).mp h)
  simpa only [Int.mul_ediv_cancel' hu, Int.mul_ediv_cancel' hv] using
    eq.mul_left' (c := d)

private lemma repeat_value {a b c : ℤ} (h : 1 < a * b * c) :
    ∃ i j : ℕ, 0 < i ∧ i < j ∧ j ≤ (a * b * c).natAbs + 1 ∧
      Congruent (a * b * c) (S^[j] (a, b, c)) (S^[i] (a, b, c)) := by
  have nz : a * b * c ≠ 0 := by omega
  have : NeZero a.natAbs := ⟨Int.natAbs_ne_zero.mpr fun e => nz (by simp [e])⟩
  have : NeZero b.natAbs := ⟨Int.natAbs_ne_zero.mpr fun e => nz (by simp [e])⟩
  have : NeZero c.natAbs := ⟨Int.natAbs_ne_zero.mpr fun e => nz (by simp [e])⟩
  let M := (a * b * c).natAbs
  let key (n : Fin (M + 1)) : ZMod c.natAbs × ZMod a.natAbs × ZMod b.natAbs :=
    let u := S^[n.val] (a, b, c)
    (↑(u.1 * u.2.1 / (a * b)), ↑(u.2.1 * u.2.2 / (b * c)), ↑(u.2.2 * u.1 / (c * a)))
  obtain ⟨i, j, ne, eq⟩ := Fintype.exists_ne_map_eq_of_card_lt key (by
    simp only [Fintype.card_prod, ZMod.card, Fintype.card_fin, M, Int.natAbs_mul]
    rw [mul_comm c.natAbs]
    exact Nat.lt_succ_self _)
  obtain ⟨i, j, lt, eq⟩ : ∃ i j, i < j ∧ key j = key i := by
    rcases ne.lt_or_gt with lt | gt
    · exact ⟨i, j, lt, eq.symm⟩
    exact ⟨j, i, gt, eq⟩
  refine ⟨i.val + 1, j.val + 1, by omega, by omega, Nat.succ_le_succ (by omega), ?_⟩
  obtain ⟨x, y, z⟩ := factors a b c j.val
  obtain ⟨x', y', z'⟩ := factors a b c i.val
  obtain ⟨p, q, r⟩ := Prod.mk.inj eq |>.imp_right Prod.mk.inj
  have xy := recover (mul_dvd_mul x y) (mul_dvd_mul x' y') (e := c) p
  have yz := recover (mul_dvd_mul y z) (mul_dvd_mul y' z') (e := a) q
  have zx := recover (mul_dvd_mul z x) (mul_dvd_mul z' x') (e := b) r
  rw [show b * c * a = a * b * c by ring] at yz
  rw [show c * a * b = a * b * c by ring] at zx
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
  exact ⟨xy.sub zx, yz.sub xy, zx.sub yz⟩

public theorem solution {a b c : ℤ} (h : 1 < a * b * c) :
    ∃ n₀ k : ℕ, 0 < n₀ ∧ 0 < k ∧ (k : ℤ) ≤ a * b * c ∧ ∀ n ≥ n₀,
      Congruent (a * b * c) (S^[n + k] (a, b, c)) (S^[n] (a, b, c)) := by
  obtain ⟨i, j, hi, lt, bound, eq⟩ := repeat_value h
  have hm := Int.natAbs_of_nonneg (show 0 ≤ a * b * c by omega)
  refine ⟨i, j - i, hi, by omega, by omega, ?_⟩
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => rwa [Nat.add_sub_of_le lt.le]
  | succ n _ ih =>
    rw [Nat.succ_add, Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact step ih

end Bariz.Turkey.TST2001.P3
