module

public import FccHP.FinishTape

/-! The return sweep takes two transitions per bit plus the final turn. -/
@[expose] public section
namespace FccHP.Finish
open Turing TM0 NPComplete.CookLevin
open NPComplete.CookLevin.TM2to1 (StepsTo stepsTo_zero stepsTo_cons stepsTo_trans)

theorem rewind (l r : Data) :
    Run ⟨.back,dropTape l r⟩ ⟨.stop,dropTape [] (l.reverse ++ r)⟩ (2*l.length+2) := by
  induction l generalizing r with
  | nil =>
    have h : step trim ⟨.back,dropTape [] r⟩ = some ⟨.test,dropBlank r⟩ := by
      simp [step,trim,dropTape_empty_move_left]
    have e : step trim ⟨.test,dropBlank r⟩ = some ⟨.stop,dropTape [] r⟩ := by
      simp [step,trim,dropBlank_head_none,dropBlank_move_right]
    exact stepsTo_cons _ h (stepsTo_cons _ e (stepsTo_zero _ _))
  | cons x l ih =>
    have h : step trim ⟨.back,dropTape (x::l) r⟩ = some ⟨.test,dropTape l (x::r)⟩ := by
      simp [step,trim,dropTape_move_left]
    have e : step trim ⟨.test,dropTape l (x::r)⟩ = some ⟨.back,dropTape l (x::r)⟩ := by
      simp [step,trim,dropTape,Tape.write_mk']
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.mul_succ]
    exact stepsTo_cons _ h (stepsTo_cons _ e (ih (x::r)))

theorem returned (u : Data) (b : Bool) :
    Run ⟨.seek,dropTape [] (u++[b])⟩ ⟨.stop,dropTape [] u⟩
        ((u++[b]).length + (2*u.length+2+1+1)) := by
  have s := scan [] (u++[b])
  rw [List.append_nil,List.reverse_append,List.reverse_singleton,List.singleton_append] at s
  have h : step trim ⟨.seek,dropTape (b::u.reverse) []⟩ =
      some ⟨.erase,dropTape u.reverse [b]⟩ := by
    have e : (dropTape (b::u.reverse) []).head = none := rfl
    simp [step,trim,e,dropTape_move_left]
  have y : step trim ⟨.erase,dropTape u.reverse [b]⟩ =
      some ⟨.back,dropTape u.reverse []⟩ := by
    simp [step,trim,erase_one]
  have a := rewind u.reverse []
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at a
  rw [Nat.add_comm]
  exact stepsTo_trans _ s (stepsTo_cons _ h (stepsTo_cons _ y a))

end FccHP.Finish
