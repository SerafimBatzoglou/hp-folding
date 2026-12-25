module

public import SquareHP.Inventory

/-! Consequences of the input labels, including for pieces which
    may subsequently be discarded. -/
@[expose] public section
namespace SquareHP.Strip.Inventory
variable {ι : Type} [LinearOrder ι] {B : Inventory ι} {e : ℤ} {i : ι}

theorem frame_mem (h : i ∈ B.F) : i ∈ B.I := Finset.mem_union_left _ h
theorem small_mem (h : i ∈ B.T ∪ B.C) : i ∈ B.I := Finset.mem_union_right _ h

namespace Ordered
variable (O : B.Ordered e)
include O

theorem outside (h : i ∈ B.T ∪ B.C) : i ∉ B.F := Finset.disjoint_left.mp O.apart h
theorem not_token (h : i ∈ B.C) : i ∉ B.T := Finset.disjoint_right.mp O.types h

theorem three (h : i ∈ B.F) : (B.triple i).card = 3 := by
  obtain ⟨a,b,c⟩ := O.separate i h
  simp [triple,a,b,c]

theorem labels (m : i ∈ B.F) :
    Label B.Z (B.code (B.x i)) ∧ Label B.Z (B.code (B.y i)) ∧ Label B.Z (B.code (B.z i)) := by
  obtain ⟨u,v,w⟩ := O.members i m
  exact ⟨O.entry _ u,O.entry _ v,O.entry _ w⟩

theorem widths (m : i ∈ B.F) : 688*B.Z ≤ B.width i ∧ B.width i ≤ 689*B.Z ∧ B.width i % 4 = 0 :=
  frame_range (O.labels m).1 (O.labels m).2.1 (O.labels m).2.2

theorem radius (m : i ∈ B.I) (j : ℕ) :
    17*B.Z ≤ 2*B.rad i j ∧ B.rad i j ≤ 44*B.Z ∧ B.rad i j % 2 = 0 := by
  have := O.scale.pos
  unfold rad
  rcases Finset.mem_union.mp m with h|h
  · obtain ⟨u,v,w⟩ := O.labels h
    rw [ite_eq_left h]
    have := frame_bounds O.scale u v w j
    omega
  rw [ite_eq_right (O.outside h)]
  split
  · rename_i a
    have := token_bounds O.scale (O.entry i a) j
    omega
  have := cover_bounds O.scale j
  omega

theorem total_bounds :
    688*B.Z*B.F.card ≤ B.total ∧ B.total ≤ 689*B.Z*B.F.card ∧ B.total % 4 = 0 := by
  have low : ∑ _ ∈ B.F, 688*B.Z ≤ B.total :=
    Finset.sum_le_sum (fun _ m => (O.widths m).1)
  have high : B.total ≤ ∑ _ ∈ B.F, 689*B.Z :=
    Finset.sum_le_sum (fun _ m => (O.widths m).2.1)
  rw [Finset.sum_const,nsmul_eq_mul,mul_comm] at low high
  refine ⟨low,high,Int.emod_eq_zero_of_dvd ?_⟩
  exact Finset.dvd_sum fun _ m => Int.dvd_of_emod_eq_zero (O.widths m).2.2

end Ordered
end SquareHP.Strip.Inventory
