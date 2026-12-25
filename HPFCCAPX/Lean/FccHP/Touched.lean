module

public import FccHP.Boundary

/-! Forward accounting by occupied H neighbors and sites incident
to an HP backbone edge. Each touched site counts just once. -/
@[expose] public section
namespace FccHP.Fold
variable {w : Word} (f : Fold w)

def touched := f.support.filter (fun x => (f.marks x).Nonempty)

theorem mem_touched {x : Site} : x ∈ f.touched ↔ (f.marks x).Nonempty := by
  rw [touched,Finset.mem_filter]
  exact and_iff_right_of_imp (by
    rintro ⟨y,h⟩
    obtain ⟨i,rfl,_⟩ := f.mem_marks.mp h
    exact f.pos_mem i)

theorem touched_count : 3*f.touched.card + 3*doubleCount w = 6*marksCount w := by
  have both : ∑ x ∈ f.support, (f.marks x).card = 2 * marksCount w := by
    have h := f.sum_mixed f.marks f.marks_subset (fun a => f.marks_symm a) (fun _ _ => 1)
    rw [← f.marks_count]
    simpa [two_mul, ← Finset.sum_add_distrib, Nat.mul_comm] using h
  have eq : 3*f.touched.card = ∑ _ ∈ f.touched, (3 : ℕ) := by simp [Nat.mul_comm]
  rw [eq,touched,Finset.sum_filter,← f.sum_extra,← Finset.sum_add_distrib,
      show 6*marksCount w = 3*(2*marksCount w) by omega,← both,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  have := f.marks_le x
  simp only [extra,← Finset.card_pos]
  split_ifs <;> omega

def degree (x : Site) := (star x ∩ f.black).card

theorem degree_budget :
    f.deficit + 2*(∑ x ∈ f.black, f.degree x) + 3*f.touched.card = 24*(hs w).card := by
  have total : f.boundary + (∑ x ∈ f.black, f.degree x) = 12*(hs w).card := by
    have card : f.black.card = (hs w).card := Finset.card_image_of_injective _ f.unique
    rw [boundary,← Finset.sum_add_distrib,← card]
    conv_rhs => rw [Nat.mul_comm,← Nat.cast_id f.black.card,← nsmul_eq_mul,← Finset.sum_const]
    apply Finset.sum_congr rfl
    intro x h
    have eq : f.opps x = star x \ f.black := by
      ext y
      simp only [mem_opps, Opp, h, true_iff, Finset.mem_sdiff, mem_star]
    rw [eq,degree, Finset.card_sdiff_add_card_inter,card_star]
  have := f.touched_count
  have := f.deficit_boundary
  omega

end FccHP.Fold
