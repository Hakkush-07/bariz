module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Image

/-!
# Turkey Junior Mathematical Olympiad 1999, Problem 2

[Problem on AoPS](https://artofproblemsolving.com/community/c6h517019p2908470)

## Restatement

Four concentric regular pentagons are drawn with their corresponding
vertices on the same rays from the center. Join corresponding vertices
of successive pentagons. Place the numbers $1,\ldots,20$ at the vertices,
one at each. Prove that some two vertices joined by a segment have
numbers differing by more than $3$.

## Solution

Every vertex has at least three neighbors, and there is no triangle in
the graph. If every difference were at most $3$, the neighbors of $1$
would have to include $2,3,4$. So $2$ could be adjacent to neither
$3$ nor $4$. This leaves it only $1$ and $5$, a contradiction. $\square$

## Formalization

We use the labels $0,\ldots,19$. It suffices to keep the two neighbors
on the pentagon and one on the same ray at each vertex.
-/

namespace Bariz.Turkey.JMO1999.P2

open Finset

public abbrev Vertex := Fin 4 × Fin 5

public def neighbors (x : Vertex) : Finset Vertex :=
  {(x.1, x.2 + 1), (x.1, x.2 - 1),
    (if x.1 = 0 then 1 else x.1 - 1, x.2)}

private lemma local_graph : ∀ x : Vertex, #(neighbors x) = 3 ∧ x ∉ neighbors x ∧
    ∀ y ∈ neighbors x, Disjoint (neighbors x) (neighbors y) := by decide

public theorem solution (f : Vertex ≃ Fin 20) :
    ∃ x : Vertex, ∃ y ∈ neighbors x, (f x).val + 3 < (f y).val ∨
      (f y).val + 3 < (f x).val := by
  by_contra! bound
  let x := f.symm 0
  have fx : (f x).val = 0 := by simp [x]
  let val (i : Vertex) := (f i).val
  have inj : Function.Injective val := fun _ _ e => f.injective (Fin.ext e)
  have size (z : Vertex) : #((neighbors z).image val) = 3 := by
    rw [card_image_of_injective _ inj, (local_graph z).1]
  have sub : (neighbors x).image val ⊆ ({1, 2, 3} : Finset ℕ) := by
    intro j hj
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hj
    have := (bound x z hz).1
    have ne : val z ≠ val x := fun e => (local_graph x).2.1 (inj e ▸ hz)
    simp only [mem_insert, mem_singleton, val] at ne ⊢
    omega
  have eq := eq_of_subset_of_card_le sub (by rw [size]; decide)
  obtain ⟨y, hy, one⟩ := mem_image.mp (show 1 ∈ (neighbors x).image val by rw [eq]; decide)
  have few : (neighbors y).image val ⊆ ({0, 4} : Finset ℕ) := by
    intro j hj
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hj
    have ne : val z ∉ ({1, 2, 3} : Finset ℕ) := by
      rw [← eq]
      intro h
      obtain ⟨v, hv, e⟩ := mem_image.mp h
      exact disjoint_left.mp ((local_graph x).2.2 y hy) (inj e ▸ hv) hz
    have := (bound y z hz).1
    simp only [mem_insert, mem_singleton, val] at ne one ⊢
    omega
  have := (card_le_card few).trans card_le_two
  rw [size] at this
  omega

end Bariz.Turkey.JMO1999.P2
