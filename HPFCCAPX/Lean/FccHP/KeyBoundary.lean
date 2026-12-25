module

public import FccHP.ArrayVolume
public import FccHP.Boxes

/-! Treat the one-key outer layer and the internal missing visits
together. Any affected center is within one of a missing key. -/
@[expose] public section
namespace FccHP.Stack
variable {N d : ℕ} {J : Keys} {k : Grid.Key}

theorem InBox.layer (h : InBox N d J) (m : k ∈ J) : box 1 k ⊆ padded N d := by
  intro x w
  have := h k m
  simp only [box,band,padded,Finset.mem_product,Finset.mem_Icc] at w ⊢
  omega

theorem inside_cube (h : box 1 k ⊆ J) : Interior J k := by
  intro z l r
  refine ⟨h ?_,h ?_,h ?_⟩ <;>
    simp only [box,band,Finset.mem_product,Finset.mem_Icc,Grid.prevU,Grid.nextU] <;> omega

theorem InBox.boundary (h : InBox N d J) :
    ∃ I : Keys, (∀ k ∈ I, Interior J k) ∧
      (J \ I).card ≤ ((N+2)*((d+2)*(7*d+2)) - J.card)*27 := by
  let E := padded N d \ J
  let B := E.biUnion (box 1)
  have sub : J ⊆ padded N d := fun x m => h.layer m (box_refl 1 x)
  refine ⟨J \ B,?_,?_⟩
  · intro k m
    obtain ⟨j,s⟩ := Finset.mem_sdiff.mp m
    apply inside_cube
    intro x e
    by_contra w
    exact s (Finset.mem_biUnion.mpr ⟨x,Finset.mem_sdiff.mpr ⟨h.layer j e,w⟩,box_symm e⟩)
  · have incl : J \ (J \ B) ⊆ B := by
      intro k m
      obtain ⟨j,e⟩ := Finset.mem_sdiff.mp m
      by_contra t
      exact e (Finset.mem_sdiff.mpr ⟨j,t⟩)
    refine (Finset.card_le_card incl).trans ((thick_bound 1 E).trans ?_)
    rw [show E = padded N d \ J from rfl,Finset.card_sdiff_of_subset sub,padded_card]
    exact le_rfl

end FccHP.Stack
