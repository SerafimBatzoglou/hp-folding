module

public import FccHP.RepeatCostEdge

/-! Identify a global endpoint by summing over actual disjoint blocks. The edge numbering makes exactly one test succeed. -/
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

theorem unique (e : Fin (total r size)) (f : EdgeID r size → ℕ) :
    (∑ i : Fin K, ∑ j : Fin (copies r size i), ∑ k : Fin (size i),
      flag (rank (copies r size) size i j.val k.val = e.val) * f ⟨⟨i,j⟩,k⟩) =
    f ((edgeNumber r size).symm e) := by
  let t := fun a : EdgeID r size => flag ((edgeNumber r size a).val = e.val) * f a
  have w : (∑ a, t a) = f ((edgeNumber r size).symm e) := by
    simp [t,flag,Fin.val_inj,← Equiv.eq_symm_apply]
  unfold EdgeID at w
  rw [Fintype.sum_sigma] at w
  unfold BlockID at w
  rw [Fintype.sum_sigma] at w
  simp only [t,edge] at w
  exact w

theorem scan (G : ∀ i, Tripartite (Fin (nv i)) (size i))
    (d : Torus.Side) (b : Bool) (e : Fin (total r size)) :
    (∑ i : Fin K, ∑ j : Fin (copies r size i), ∑ k : Fin (size i),
      flag (rank (copies r size) size i j.val k.val = e.val) *
        rank (copies r size) nv i j.val (endpointAt (G i) d b k).val) =
    (endpointAt (repeated r G) d b e).val := by
  have w := unique r size e (fun a => (endpointAt (repeated r G) d b (edgeNumber r size a)).val)
  simp only [point,Equiv.apply_symm_apply] at w
  exact w

end FccHP.RepeatCost
