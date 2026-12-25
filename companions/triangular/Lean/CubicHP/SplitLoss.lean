module

public import CubicHP.Majority

/-! A newly false old clause contains a changed occurrence.
    Each changed occurrence belongs to one old clause. -/
@[expose] public section
namespace CubicHP.Clause.Edges
variable {l m e D H : ℕ} {F : Formula l m} {E : Edges F e}

theorem Expands.loss (h : E.Expands D H) (y : Assignment (l*3)) :
    (failures F (round F y)).card ≤ (1+H)*(failures E.splitFormula y).card := by
  let old : Fin l → Fin (l+e*2) := original
  let A := Finset.univ.filter (fun c => old c ∈ failures E.splitFormula y)
  let B := (minority F y).image Prod.fst
  have smallA : A.card ≤ (failures E.splitFormula y).card := by
    apply Finset.card_le_card_of_injOn old
    · exact fun _ a => (Finset.mem_filter.mp a).2
    · exact fun _ _ _ _ e => Sum.inl.inj (block.injective e)
  have sub : failures F (round F y) ⊆ A ∪ B := by
    intro c bad
    by_cases a : TrueAt E.splitFormula y (old c)
    · obtain ⟨k,t⟩ := a
      unfold old at t
      rw [old_var,old_sign] at t
      refine Finset.mem_union.mpr (.inr (Finset.mem_image.mpr
        ⟨(c,k),Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,rfl⟩))
      exact fun eq => (Finset.mem_filter.mp bad).2 ⟨k,eq.symm.trans t⟩
    · exact Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,a⟩⟩))
  rw [Nat.add_mul,Nat.one_mul]
  exact ((Finset.card_le_card sub).trans (Finset.card_union_le _ _)).trans
    (Nat.add_le_add smallA (Finset.card_image_le.trans (h.changes y)))

end CubicHP.Clause.Edges
