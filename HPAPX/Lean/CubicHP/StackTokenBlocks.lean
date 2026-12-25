module

public import CubicHP.StackCoordinates

/-! Inverse serial numbers for the three contiguous blocks of matching tokens. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Forms

open Clause
variable {l : ℕ}

theorem left (i : Fin (l*3*2)) :
    serial.symm (finSumFinEquiv (.inl i)) =
      Token.choice (alts.symm i).1 (alts.symm i).2 := by
  obtain ⟨⟨o,b⟩,rfl⟩ := alts.surjective i
  rw [Equiv.symm_apply_apply]
  exact serial.symm_apply_apply (.choice o b)

theorem middle (i : Fin (l*3)) :
    serial.symm (finSumFinEquiv (.inr (finSumFinEquiv (.inl i)))) =
      Token.special (Edges.index.symm i) := by
  obtain ⟨o,rfl⟩ := Edges.index.surjective i
  rw [Equiv.symm_apply_apply]
  exact serial.symm_apply_apply (.special o)

theorem right (i : Fin (l*3*2*2)) :
    serial.symm (finSumFinEquiv (.inr (finSumFinEquiv (.inr i)))) =
      Token.spare (alts.symm (finProdFinEquiv.symm i).1).1
        (alts.symm (finProdFinEquiv.symm i).1).2 (finProdFinEquiv.symm i).2 := by
  obtain ⟨⟨a,j⟩,rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨o,b⟩,rfl⟩ := alts.surjective a
  simp only [Equiv.symm_apply_apply]
  exact serial.symm_apply_apply (.spare o b j)

end CubicHP.Machine.Stack.Forms
