module

public import CubicHP.AssignRows

/-! The row choices are injective in the second and third parts.
    Only variables assigned false rotate their occurrence cycles. -/
@[expose] public section
namespace CubicHP.Clause
open Token
variable {l m : ℕ} {F : Formula l m} {C : Cycle F} {M : Finset (Fin (triples l))}

variable (F : Formula l m) (x : Assignment m) (k : Fin l → Fin 3)

theorem alternatives_inj : Function.Injective (alternatives F x k) := by
  rintro (a|a) (b|b) h <;> simp only [alternatives,Prod.mk.injEq] at h
  · rw [h.1]
  · obtain ⟨rfl,e⟩ := h
    exact ((other _) e.symm).elim
  · obtain ⟨eq,e⟩ := h
    rw [eq] at e
    exact ((other _) e).elim
  · rw [shifted_inj k h.1]

theorem step_var (C : Cycle F) (i : Occ l) (b : Bit) :
    F.var (step C i b) = F.var i := by
  unfold step
  split
  · rfl
  · exact C.same _

theorem move_inj (C : Cycle F) : Function.Injective (fun i => step C i (x (F.var i))) := by
  intro i j e
  have eq := congrArg F.var e
  simp only [step_var] at eq
  simp only [step,eq] at e
  split at e
  · exact e
  · exact C.next.injective e

theorem second_inj (C : Cycle F) :
    Function.Injective (fun r => second C (chooseRow F x k r)) := by
  rintro (a|a) (b|b) e <;> dsimp only at e
  · exact congrArg Sum.inl (move_inj F x C (Sum.inl.inj e))
  · rw [clause_second] at e
    contradiction
  · rw [clause_second] at e
    contradiction
  · rwa [clause_second,clause_second] at e

end CubicHP.Clause
