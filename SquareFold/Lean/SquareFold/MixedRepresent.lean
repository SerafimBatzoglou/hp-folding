module

public import SquareFold.MixedOrder

/-! A retained reference covers at most two sites. Charge a discarded
reference at most twice across the union of all tested groups. -/
@[expose] public section
namespace SquareFold.Mixed
open SquareHP SquareFold.Units Swing Swing.Arcs
variable {w : Word} {A B : Finset (Idx w)} {rev : Bool} {V G : Finset ℤ}
    {u z x : ℤ}

theorem covered_precise (m : x ∈ X rev B) :
    (∃ y ∈ mids rev B, y-1 = x ∨ y+1 = x) ∨ ∃ y ∈ singles rev B, y-1 = x := by
  let y := -1-x
  have e : y ∈ Y rev B := reflected.mpr (by unfold y; rwa [sub_sub_cancel])
  let h := rep (Y rev B) y
  have p : h ∈ heads (Y rev B) := rep_mem e
  have k : y = h ∨ h ∈ pairs (Y rev B) ∧ y = h+2 := (rep_eq p).mp rfl
  by_cases a : h ∈ pairs (Y rev B)
  · refine .inl ⟨-2-h,Finset.mem_image_of_mem (fun i => -2-i) a,?_⟩
    unfold y at k
    omega
  refine .inr ⟨-h,Finset.mem_image_of_mem (fun i => -i)
    (Finset.mem_sdiff.mpr ⟨p,a⟩),?_⟩
  have e := k.resolve_right (fun i => a i.1)
  unfold y at e
  omega

theorem covered (m : x ∈ X rev B) : ∃ y ∈ tokens rev B, y-1 = x ∨ y+1 = x := by
  rcases covered_precise m with ⟨y,i,r⟩|⟨y,i,r⟩
  · exact ⟨y,Finset.mem_union_left _ i,r⟩
  exact ⟨y,Finset.mem_union_right _ i,.inl r⟩

theorem covers (v : V ⊆ tokens rev B) (g : G ⊆ X rev B) :
    G.card ≤ 2*((reps V G).card + (units B - V.card)) := by
  let R := reps V G ∪ (tokens rev B \ V)
  have bound : R.card ≤ (reps V G).card + (units B - V.card) := by
    rw [← (token_count rev B).1,← Finset.card_sdiff_of_subset v]
    exact Finset.card_union_le _ _
  have sub : G ⊆ R.image (·-1) ∪ R.image (·+1) := by
    intro x m
    obtain ⟨y,t,k⟩ := covered (g m)
    have r : y ∈ R := by
      by_cases i : y ∈ V
      · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨i,?_⟩)
        rcases k with a|a
        · exact .inl (a.symm ▸ m)
        exact .inr (a.symm ▸ m)
      exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨t,i⟩)
    rcases k with a|a
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_,r,a⟩)
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,r,a⟩)
  have total := ((Finset.card_le_card sub).trans (Finset.card_union_le _ _)).trans
    (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
  omega

theorem count_one (v : V ⊆ tokens rev B) (u : ℤ) :
    outY rev A B u ≤ 2*((reps V (X rev (partY rev A B u))).card + (units B-V.card)) := by
  have sub : X rev (partY rev A B u) ⊆ X rev B := Finset.image_mono _ partY_sub
  have h := covers v sub
  rw [X_card] at h
  exact h

theorem count_two (v : V ⊆ tokens rev B) (ne : u ≠ z) :
    outY rev A B u + outY rev A B z ≤ 2*((reps V (X rev (partY rev A B u))).card +
      (reps V (X rev (partY rev A B z))).card + (units B-V.card)) := by
  have dis : Disjoint (partY rev A B u) (partY rev A B z) := by
    apply Finset.disjoint_left.mpr
    exact fun _ i j => ne ((Finset.mem_filter.mp i).2.symm.trans (Finset.mem_filter.mp j).2)
  have sub : X rev (partY rev A B u ∪ partY rev A B z) ⊆ X rev B :=
    Finset.image_mono _ (Finset.union_subset partY_sub partY_sub)
  have c := covers v sub
  rw [X_card,Finset.card_union_of_disjoint dis,X,Finset.image_union,reps_union] at c
  exact c.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Finset.card_union_le _ _) _))

end SquareFold.Mixed
