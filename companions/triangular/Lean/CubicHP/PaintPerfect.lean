module

public import CubicHP.Paint
public import CubicHP.ThresholdGuarantee

/-! A perfect matching covers every element once, so all internal
    and shared AC edges are covered by the painted packing. -/
@[expose] public section
namespace CubicHP.Patch
variable {p n : ℕ} (S : System p n)

variable {S} {M : Finset (Fin p)}

theorem all_parts (h : Matching S M) (full : M.card = n) (d : Fin 3) (x : Fin n) :
    ∃ t ∈ M, S t d = x := by
  have eq := Finset.eq_univ_of_card (M.image (fun t => S t d))
    (by rw [Finset.card_image_of_injOn (h d),full,Fintype.card_fin])
  exact Finset.mem_image.mp (eq.symm ▸ Finset.mem_univ x)

theorem paint_cover (C : Covered S) (h : Matching S M) (full : M.card = n) :
    (paint S M).image (ref .ac) = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro e
  obtain ⟨t,i,rfl⟩ := edge_cover C e
  by_cases m : t ∈ M
  · exact Finset.mem_image.mpr ⟨V S t i,painted.mpr ⟨t,i,.inl ⟨m,rfl⟩⟩,rfl⟩
  rcases cases_pos (d := 27) i with ⟨j,rfl⟩|⟨j,rfl⟩
  · exact Finset.mem_image.mpr ⟨U S t (inner j),
      painted.mpr ⟨t,_,.inr ⟨m,j.isLt,rfl⟩⟩,rfl⟩
  · obtain ⟨u,b,same⟩ := all_parts h full (part j) (S t (part j))
    exact Finset.mem_image.mpr ⟨V S u (rim j),
      painted.mpr ⟨u,_,.inl ⟨b,rfl⟩⟩,(rim_iff S).mpr same⟩

theorem perfect (C : Covered S) (h : Matching S M) (full : M.card = n) :
    Threshold.Perfect (graph C) := by
  refine ⟨paint S M,paint_packing C h,?_⟩
  rw [← Finset.card_image_of_injOn (paint_inj h .ac),paint_cover C h full,
    Finset.card_univ,Fintype.card_fin]

end CubicHP.Patch
