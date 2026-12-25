module

public import CubicHP.Satisfied

/-! Charge every failed clause to an uncovered first-part row.
    A missing variable row can affect at most B clauses. A missing
    clause row can affect at most its own clause. -/
@[expose] public section
namespace CubicHP.Clause
open Token
variable {l m : ℕ} {F : Formula l m} {C : Cycle F} {M : Finset (Fin (triples l))}

def touched (F : Formula l m) : Row l → Finset (Fin l)
  | .inl i => (Finset.univ.filter (fun j => F.var j = F.var i)).image Prod.fst
  | .inr i => {i.1}

theorem touched_bound {B : ℕ} (b : 1 ≤ B) (deg : Bounded F B) (r : Row l) :
    (touched F r).card ≤ B := by
  cases r with
  | inl i => exact Finset.card_image_le.trans (deg _)
  | inr i => simpa [touched] using b

theorem charge (h : Patch.Matching (system C) M) :
    failures F (assignment F M) ⊆
      (missing C M).biUnion (fun r => touched F (rows.symm r)) := by
  intro c bad
  have no := (Finset.mem_filter.mp bad).2
  by_cases m : rows (.inr (c,0)) ∈ missing C M
  · exact Finset.mem_biUnion.mpr ⟨_,m,by rw [Equiv.symm_apply_apply]; simp [touched]⟩
  obtain ⟨k,hit⟩ := special_hit m
  have miss : ¬Whole F M (F.var (c,k)) := fun whole => no (special_true h whole hit)
  unfold Whole at miss
  push Not at miss
  obtain ⟨i,e,absent⟩ := miss
  have mn : rows (.inl i) ∈ missing C M := by
    by_contra hm
    obtain ⟨x,t⟩ := variable_hit hm
    exact absent x t
  refine Finset.mem_biUnion.mpr ⟨_,mn,?_⟩
  rw [Equiv.symm_apply_apply]
  exact Finset.mem_image.mpr ⟨(c,k),Finset.mem_filter.mpr ⟨Finset.mem_univ _,e.symm⟩,rfl⟩

theorem loss {B : ℕ} (b : 1 ≤ B) (deg : Bounded F B) (h : Patch.Matching (system C) M) :
    (failures F (assignment F M)).card ≤ B*(size l-M.card) := by
  have eq : (missing C M).card = size l - M.card := by
    rw [missing,Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ,Fintype.card_fin,Finset.card_image_of_injOn (h 0)]
  refine ((Finset.card_le_card (charge h)).trans Finset.card_biUnion_le).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => B) (fun _ _ => touched_bound b deg _)).trans ?_
  rw [Finset.sum_const,smul_eq_mul,eq,Nat.mul_comm]

end CubicHP.Clause
