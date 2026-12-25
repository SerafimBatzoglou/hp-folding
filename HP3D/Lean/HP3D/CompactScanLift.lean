module

public import HP3D.CompactScanCone

/-! A finite family of possible prices per vertex suffices for a scalar circulation bound. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Scan

abbrev Cost := Space (Fin 22)
abbrev LinearCost := Cost →ₗ[ℝ] ℝ

def price (f : LinearCost) (V : List ℕ) (read : ℕ → Cost) :=
  if e : V.toFinset.Nonempty then V.toFinset.inf' e fun i => f (read i) else 0

theorem price_le (f : LinearCost) {V : List ℕ} {x : ℕ} (read : ℕ → Cost) (v : x ∈ V) :
    price f V read ≤ f (read x) := by
  have a : x ∈ V.toFinset := List.mem_toFinset.mpr v
  rw [price,dite_eq_left (show V.toFinset.Nonempty from ⟨x,a⟩)]
  exact inf'_le _ a

theorem realized (f : LinearCost) {V : List ℕ} (read : ℕ → Cost) (n : V ≠ []) :
    ∃ x ∈ V, price f V read = f (read x) := by
  obtain ⟨x,v⟩ := List.exists_mem_of_ne_nil _ n
  have e : V.toFinset.Nonempty := ⟨x,List.mem_toFinset.mpr v⟩
  rw [price,dite_eq_left e]
  obtain ⟨y,t,u⟩ := Finset.exists_mem_eq_inf' e (fun i => f (read i))
  exact ⟨y,List.mem_toFinset.mp t,u⟩

def Good (R : Fin 74 → Cost) (f : LinearCost) := ∀ i, 0 ≤ f (R i)

theorem telescope {p : ArcId → ℝ} (h : Flow p) (W : ArcId → Cost)
    (V : VertexId → List ℕ) (read : ℕ → Cost) (f : LinearCost)
    (step : ∀ j, V (src j) ≠ [] ∧ ∀ x ∈ V (src j), ∃ y ∈ V (dst j),
      f (read y) ≤ f (read x)+f (W j)) :
    0 ≤ f (∑ j, p j • W j) := by
  rw [map_sum]
  have e := h.balance (fun u => price f (V u) read)
  rw [← e]
  apply sum_le_sum
  intro j _
  obtain ⟨x,xv,xe⟩ := realized f read (step j).1
  obtain ⟨y,yv,ye⟩ := (step j).2 x xv
  rw [xe,map_smul,smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (by linarith only [price_le f read yv,ye]) (h.nonneg j)

end Scan

end
end HP3D.Profile.Compact
