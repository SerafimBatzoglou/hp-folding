module

public import CubicHP.DistinctRows

/-! Selecting one triple for every first-part row gives a perfect
    matching whenever the formula is satisfiable. -/
@[expose] public section
namespace CubicHP.Clause
open Token
variable {l m : ℕ} {F : Formula l m} {C : Cycle F} {M : Finset (Fin (triples l))}

theorem three_cases (h : Fin 3) : h = 0 ∨ h = 1 ∨ h = 2 := by decide +revert

theorem complete (C : Cycle F) {x : Assignment m} (ok : ∀ c, TrueAt F x c) :
    ∃ M, Patch.Matching (system C) M ∧ M.card = size l := by
  unfold TrueAt at ok
  choose k hit using ok
  let pick := fun r => serial (chooseRow F x k r)
  have inj : Function.Injective pick := by
    intro a b e
    have eq := congrArg first (serial.injective e)
    rwa [choose_first,choose_first] at eq
  refine ⟨Finset.univ.image pick,?_,?_⟩
  · intro h t ht u hu
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hu
    intro e
    apply congrArg pick
    rcases three_cases h with rfl|rfl|rfl
    · simpa only [pick,first_eq,Equiv.apply_eq_iff_eq,choose_first] using e
    · simp only [pick,second_eq,Equiv.apply_eq_iff_eq] at e
      exact second_inj F x k C e
    · simp only [pick,third_eq,Equiv.apply_eq_iff_eq,choose_third F x k hit] at e
      exact alternatives_inj F x k e
  · rw [Finset.card_image_of_injective _ inj,Finset.card_univ,
      Fintype.card_congr (rows (l := l)),Fintype.card_fin]

end CubicHP.Clause
