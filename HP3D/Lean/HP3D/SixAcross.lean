module

public import HP3D.SixHoles

/-! Charge the realized transverse objective to geometric edges among the deleted sites of consecutive rows. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

open Returns Columns Parse Accounts MaskRows
noncomputable section
namespace Missing

open FaceRows
variable {ι : Type} {t : Sample} {s : ℕ}

def gone (F : FaceRows ι t) (a : ι → Fin s) (i : ι) :=
  holes (F.panel i).line.chunks (a i).val (F.level i)

theorem across (F : FaceRows ι t) (a : ι → Fin s) (i j : ι)
    (e : F.level j=F.level i+1) (W : ℤ) :
    ∑ x ∈ grid s W, five F i j x a ≤ (links (gone F a i) (gone F a j):ℝ) := by
  let P := fun p : ℤ × Fin 5 =>
    p.1 ∈ mask (low p.2) (a i).val (F.panel i).line.chunks ∧
    p.1-MaskRows.offset p.2 ∈ mask (high p.2) (a j).val (F.panel j).line.chunks
  let E := (grid s W ×ˢ univ).filter P
  have sub : E.image (bond (F.level i)) ⊆ Lower.bonds (gone F a i) (gone F a j) := by
    intro z h
    obtain ⟨⟨x,k⟩,d,rfl⟩ := mem_image.mp h
    obtain ⟨l,r⟩ := (mem_filter.mp d).2
    apply bond_mem.mpr
    exact ⟨member l,by unfold gone; rw [e]; exact member r,bond_adj ..⟩
  have c := card_le_card sub
  rw [card_image_of_injective _ (bond_inj _),bonds_card] at c
  refine le_trans ?_ (Nat.cast_le.mpr c)
  simp only [E,card_filter,sum_product,Nat.cast_sum]
  apply sum_le_sum
  intro x _
  apply sum_le_sum
  intro k _
  simp only [MaskRows.pair,sight,P]
  split_ifs <;> norm_num
  tauto

end Missing
end

end Tiles

end HP3D.Profile.Runs
