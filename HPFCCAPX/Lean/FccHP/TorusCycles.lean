module

public import FccHP.TorusArcs

/-! Any oriented triangle rotates to begin with a diagonal.
Its third point then determines which elementary face it is. -/
@[expose] public section
namespace FccHP.Torus
variable {p q u v x y z : Point} {s t : Side}

theorem one_diagonal (a : Step x y) (b : Step y z) (c : Step z x) :
    y = north (west x) ∨ z = north (west y) ∨ x = north (west z) := by
  rcases a with a|a|a
  · exact .inl a
  all_goals
    rcases b with b|b|b
    · exact .inr (.inl b)
    all_goals
      rcases c with c|c|c
      · exact .inr (.inr c)
      all_goals
        simp only [east,south,succ,pred,Prod.ext_iff,Fin.ext_iff] at a b c
        omega

theorem third (b : Step (north p) z) (c : Step z (east p)) :
    z = p ∨ z = east (north p) := by
  rcases b with rfl|rfl|rfl
  · rcases c with c|c|c <;>
      simp only [east,north,west,south,succ,pred,Prod.ext_iff,Fin.ext_iff] at c <;> omega
  · exact .inl (by simp [south,north,pred_succ])
  · exact .inr rfl

theorem up_of_three (a : down p) (b : down (west p)) (c : down (south p)) : up p := by
  simp only [down,up,west,south,pred] at *
  omega

theorem east_west (p : Point) : east (west p) = p := by simp [east,west,succ_pred]

theorem split_diagonal (h : y = north (west x)) (b : Step y z) (c : Step z x) :
    ∃ p, x = east p ∧ y = north p ∧ (z = p ∨ z = east (north p)) := by
  refine ⟨west x,(east_west x).symm,h,third (by rw [← h]; exact b) ?_⟩
  rw [east_west]
  exact c

end FccHP.Torus
