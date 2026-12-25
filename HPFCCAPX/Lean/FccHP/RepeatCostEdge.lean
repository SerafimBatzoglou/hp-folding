module

public import FccHP.RepeatCostNumber

/-! In the repeated graph, the same level and copy prefix both the edge identifier and its two endpoint identifiers. -/
@[expose] public section
namespace FccHP.RepeatCost
open Port (endpoint Fast)
open Program NPComplete.CookLevin Tripartite Graded
open Format (Input)
open Column (reindex Read Family)
open Scan (cell flag)
open Iterate (Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k m n : S → ℕ} {N M K A B D : ℕ} {v l : S → ℕ} {T W : ℕ} {R : ℚ}
variable {g t : S → Fin K → ℕ} {H : ∀ s i, Tripartite (Fin (t s i)) (g s i)}

open TorusCost (endpointAt)

variable (r : ℕ) (size nv : Fin K → ℕ)

theorem edge (i : Fin K) (j : Fin (copies r size i)) (k : Fin (size i)) :
    (edgeNumber r size ⟨⟨i,j⟩,k⟩).val = rank (copies r size) size i j.val k.val :=
  numbered _ _ _ _ _ _ (atRank (copies r size) size i j k)

theorem vertex (i : Fin K) (j : Fin (copies r size i)) (k : Fin (nv i)) :
    (vertexNumber r size nv ⟨⟨i,j⟩,k⟩).val = rank (copies r size) nv i j.val k.val :=
  numbered _ _ _ _ _ _ (atRank (copies r size) nv i j k)

theorem point (G : ∀ i, Tripartite (Fin (nv i)) (size i))
    (d : Torus.Side) (b : Bool) (i : Fin K) (j : Fin (copies r size i)) (k : Fin (size i)) :
    (endpointAt (repeated r G) d b (edgeNumber r size ⟨⟨i,j⟩,k⟩)).val =
      rank (copies r size) nv i j.val (endpointAt (G i) d b k).val := by
  rw [← vertex]
  change (endpointAt (repeated r G) d b (idx (edgeNumber r size) ⟨i,j⟩ k)).val = _
  fin_cases d <;> cases b <;>
    simp [endpointAt,TorusCost.pair,repeated,batch,batch_row] <;> rfl

end FccHP.RepeatCost
