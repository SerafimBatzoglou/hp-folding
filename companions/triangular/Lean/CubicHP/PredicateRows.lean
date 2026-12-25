module

public import CubicHP.Predicates

/-! Interpret the actual clauses. The first state is true. For a
    forbidden pattern the last state is false. While the pattern
    agrees with the inputs, a true state forces the following one. -/
@[expose] public section
namespace CubicHP.Constraint
open Clause

variable {l m k : ℕ} (T : Tests l m k) (y : Assignment (vars l m k)) (b : Block l k)
def project (x : Fin m) := y (wire (l := l) (k := k) (.inl x))
def state (i : Fin (k+1)) := y (wire (.inr (b,i)))

theorem unit_iff (h : Fin 2) :
    pass T y b (.inl h) ↔
    if h = 0 ∨ T.accepts b.1 b.2 then state y b 0 = 1
    else state y b (Fin.last k) = 0 := by
  unfold pass
  by_cases e : h = 0 ∨ T.accepts b.1 b.2 <;> simp [literal,e,state]

theorem transition (i : Fin k) :
    pass T y b (.inr i) ↔
      state y b i.castSucc = 0 ∨ project y (T.address b.1 i) = neg (b.2 i) ∨
      state y b i.succ = 1 := by
  constructor
  · rintro ⟨a,e⟩
    rcases three_cases a with rfl|rfl|rfl
    · exact .inl e
    · exact .inr (.inl e)
    · exact .inr (.inr e)
  · rintro (e|e|e)
    · exact ⟨0,e⟩
    · exact ⟨1,e⟩
    · exact ⟨2,e⟩

end CubicHP.Constraint
