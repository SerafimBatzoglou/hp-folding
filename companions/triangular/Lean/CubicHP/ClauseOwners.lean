module

public import CubicHP.ClauseComplete

/-! Provide an incident triple for each of the six rows per
    clause in every part, including isolated variable cycles. -/
@[expose] public section
namespace CubicHP.Clause
open Token
variable {l m : ℕ} {F : Formula l m} {C : Cycle F} {M : Finset (Fin (triples l))}

def witness : Row l → Token l
  | .inl i => choice i 1
  | .inr (c,k) => if k = 0 then special (c,0) else spare (c,0) 0 (low k)

theorem witness_row (C : Cycle F) (r : Row l) :
    first (witness r) = r ∧ second C (witness r) = r := by
  rcases r with i|⟨c,k⟩
  · exact ⟨rfl,rfl⟩
  · by_cases h : k = 0
    · subst k
      exact ⟨rfl,rfl⟩
    · simp [first,second,witness,h,fill_low _ h]

def owner (h : Fin 3) (z : Fin (size l)) : Fin (triples l) :=
  if h = 2 then
    let a := alts.symm z
    serial (choice a.1 (neg a.2))
  else serial (witness (rows.symm z))

def covered (C : Cycle F) : Patch.Covered (system C) where
  owner := owner
  covers h z := by
    rcases three_cases h with rfl|rfl|rfl
    · change system C (serial (witness (rows.symm z))) 0 = _
      rw [first_eq,(witness_row C _).1,Equiv.apply_symm_apply]
    · change system C (serial (witness (rows.symm z))) 1 = _
      rw [second_eq,(witness_row C _).2,Equiv.apply_symm_apply]
    · simp [owner,third_eq,third,involutive]

end CubicHP.Clause
