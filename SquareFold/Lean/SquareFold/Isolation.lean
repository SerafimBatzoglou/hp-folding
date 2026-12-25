module

public import SquareFold.ArmCoordinates

/-! At most one site of a given arm can be lost per selected
backbone edge when counting isolated sites. -/
@[expose] public section
namespace SquareFold.Units
open SquareHP
variable {w : Word}

def isolated (s t : Finset (Idx w)) := s.filter fun i => ¬ ∃ j ∈ t, Along i j

theorem isolated_bound (s t : Finset (Idx w)) :
    s.card ≤ (isolated s t).card+(edges s t).card := by
  let lost := s.filter fun i => ∃ j ∈ t, Along i j
  have le : lost.card ≤ (edges s t).card := by
    apply le_trans _ (Finset.card_image_le (s := edges s t) (f := Prod.fst))
    apply Finset.card_le_card
    intro i h
    obtain ⟨hi,j,hj,bond⟩ := Finset.mem_filter.mp h
    exact Finset.mem_image.mpr ⟨(i,j),Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hi,hj⟩,bond⟩,rfl⟩
  have eq : lost.card+(isolated s t).card = s.card :=
    Finset.card_filter_add_card_filter_not _
  omega

theorem edges_symm (s t : Finset (Idx w)) : (edges s t).card = (edges t s).card := by
  have swap {s t : Finset (Idx w)} {p : Idx w × Idx w}
      (h : p ∈ edges s t) : p.swap ∈ edges t s := by
    obtain ⟨mem,bond⟩ := Finset.mem_filter.mp h
    obtain ⟨a,b⟩ := Finset.mem_product.mp mem
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨b,a⟩,Or.symm bond⟩
  exact Finset.card_bij (fun p _ => p.swap) (fun _ => swap)
    (fun _ _ _ _ e => Prod.swap_injective e) (fun p h => ⟨_,swap h,rfl⟩)

end SquareFold.Units
