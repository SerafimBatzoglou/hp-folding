module

public import FccHP.KeepPrepare

/-! Refill the blank interval with a unary length and rewind over the saved input. -/
@[expose] public section
namespace FccHP.Keep
open Turing TM0 NPComplete.CookLevin
open NPComplete.CookLevin.TM2to1 (StepsTo stepsTo_zero stepsTo_cons stepsTo_trans stepsTo_cons_inv)
open Source (Device Symbol Config)
open Format (Data)
variable {D : Device} {i j n k m t : ℕ} {u v a : Data}

variable (D : Device)

theorem rewind (r : Data) :
    Run D ⟨.rewind,dropTape [] r |>.move .left⟩
      ⟨.stop,dropTape [] r⟩ 1 := by
  rw [dropTape_empty_move_left]
  have e : step (driver D) ⟨.rewind,dropBlank r⟩ = some ⟨.stop,dropTape [] r⟩ := by
    simp [step,driver,dropBlank_head_none,dropBlank_move_right]
  exact stepsTo_cons _ e (stepsTo_zero _ _)

theorem returnLeft (l r : Data) :
    Run D ⟨.rewind,(dropTape l r).move .left⟩
      ⟨.stop,dropTape [] (l.reverse ++ r)⟩ (l.length+1) := by
  induction l generalizing r with
  | nil => exact rewind D r
  | cons b l ih =>
    have e : step (driver D) ⟨.rewind,dropTape l (b::r)⟩ =
        some ⟨.rewind,(dropTape l (b::r)).move .left⟩ := by
      simp [step,driver,dropTape_head_some]
    rw [dropTape_move_left,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact stepsTo_cons _ e (ih (b::r))

theorem returnStart (l r : Data) (p : l ≠ []) :
    Run D ⟨.back,dropTape l r⟩ ⟨.stop,dropTape [] (l.reverse ++ r)⟩ (l.length+2) := by
  have e : step (driver D) ⟨.back,dropTape l r⟩ =
      some ⟨.fill,(dropTape l r).move .left⟩ := by simp [step,driver]
  cases l with
  | nil =>
    contradiction
  | cons b l =>
    rw [dropTape_move_left] at e
    have h : step (driver D) ⟨.fill,dropTape l (b::r)⟩ =
        some ⟨.rewind,(dropTape l (b::r)).move .left⟩ := by
      simp [step,driver,dropTape_head_some]
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact stepsTo_cons _ e (stepsTo_cons _ h (returnLeft D l (b::r)))
end FccHP.Keep
