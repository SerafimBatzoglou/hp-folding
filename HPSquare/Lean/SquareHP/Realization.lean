module

public import SquareHP.WrittenFold

/-! Unconditional completeness of the geometric construction.
    The input to this theorem is only the balanced list of triples. -/
@[expose] public section
namespace SquareHP.Rails.Instance
variable {A : Instance}

theorem Assignment.realized (P : A.Assignment) : ∃ f, P.Realizes f := by
  obtain ⟨v,T,d,r⟩ := P.full_rows
  obtain ⟨g,u⟩ := r.place
  exact ⟨g,v,d,fun x _ => u x⟩

theorem completeness {M : Finset ℕ} (m : A.Feasible M) :
    ∃ f : Fold A.word, A.s.ceiling ≤ f.score+5256*(A.s.q-M.card) :=
  A.drawing_bound m Assignment.realized

theorem optimum_lower {M : Finset ℕ} (m : A.Feasible M) :
    A.s.ceiling ≤ optimum A.word + 5256*(A.s.q-M.card) := by
  obtain ⟨f,h⟩ := completeness m
  exact h.trans (Nat.add_le_add_right f.le_optimum _)

theorem perfect {M : Finset ℕ} (m : A.Feasible M) (p : M.card = A.s.q) :
    optimum A.word = A.s.ceiling := by
  have l := optimum_lower m
  have u : optimum A.word ≤ A.s.ceiling := A.upper (best_exists A.word).choose
  omega

end SquareHP.Rails.Instance
