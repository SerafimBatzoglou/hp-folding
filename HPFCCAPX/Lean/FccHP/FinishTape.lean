module

public import NPComplete.CookLevin.Machines.DropTrailingFalse

/-! Remove exactly one final symbol, preserving any suffix of zero bits and the empty output. -/
@[expose] public section
namespace FccHP.Finish
open Turing TM0 NPComplete.CookLevin
open NPComplete.CookLevin.TM2to1 (StepsTo stepsTo_zero stepsTo_cons stepsTo_trans)

abbrev Data := List Bool

inductive Phase where
  | seek | erase | back | test | stop
  deriving DecidableEq

instance : Fintype Phase := ⟨{.seek,.erase,.back,.test,.stop},by intro x; cases x <;> simp⟩

instance : Inhabited Phase := ⟨.seek⟩

def trim : Machine (Option Bool) Phase
  | .seek, some _ => some (.seek, .move .right)
  | .seek, none => some (.erase, .move .left)
  | .erase, _ => some (.back, .write none)
  | .back, _ => some (.test, .move .left)
  | .test, some b => some (.back, .write (some b))
  | .test, none => some (.stop, .move .right)
  | .stop, _ => none

abbrev Run := StepsTo (step trim)

theorem erase_one (l : Data) (b : Bool) :
    (dropTape l [b]).write none = dropTape l [] := by
  simp only [dropTape,Tape.write_mk']
  apply congrArg (Tape.mk' _)
  apply Quotient.sound'
  exact Or.inr ⟨1,by simp [default]⟩

theorem scan (l a : Data) :
    Run ⟨.seek,dropTape l a⟩ ⟨.seek,dropTape (a.reverse ++ l) []⟩ a.length := by
  induction a generalizing l with
  | nil => exact stepsTo_zero _ _
  | cons x a ih =>
    have h : step trim ⟨.seek,dropTape l (x::a)⟩ = some ⟨.seek,dropTape (x::l) a⟩ := by
      simp [step,trim,dropTape_head_some,dropTape_move_right]
    rw [List.reverse_cons]
    simpa [List.append_assoc] using stepsTo_cons _ h (ih (x::l))

end FccHP.Finish
