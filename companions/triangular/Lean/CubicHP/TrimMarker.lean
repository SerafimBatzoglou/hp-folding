module

public import CubicHP.SourceTransfer
public import NPComplete.CookLevin.Machines.RawDecodeGeneric
public import NPComplete.CookLevin.Machines.Drop

/-! Erase one final marker in linear time, preserving all payload bits and restoring the head. -/
@[expose] public section
namespace CubicHP.Machine.Trim

open NPComplete.CookLevin Turing
open NPComplete.CookLevin.TM2to1 (StepsTo stepsTo_cons stepsTo_trans stepsTo_zero)

def machine : TM0.Machine (Option Bool) (Fin 5)
  | 0, some _ => some (0, .move .right)
  | 0, none => some (1, .move .left)
  | 1, _ => some (2, .write none)
  | 2, _ => some (3, .move .left)
  | 3, some _ => some (3, .move .left)
  | 3, none => some (4, .move .right)
  | 4, _ => none

theorem scan (l r : Tape) :
    StepsTo (TM0.step machine) ⟨0,dropTape l r⟩ ⟨0,dropTape (r.reverse ++ l) []⟩ r.length := by
  induction r generalizing l with
  | nil => exact stepsTo_zero _ _
  | cons b r ih =>
    have step : TM0.step machine ⟨0,dropTape l (b::r)⟩ =
        some ⟨0,dropTape (b::l) r⟩ := by rw [← dropTape_move_right]; rfl
    simpa using stepsTo_cons _ step (ih (b::l))

theorem back (l r : Tape) :
    StepsTo (TM0.step machine) ⟨3,(dropTape l r).move Dir.left⟩
      ⟨4,dropTape [] (l.reverse ++ r)⟩ (l.length + 1) := by
  induction l generalizing r with
  | nil =>
    rw [dropTape_empty_move_left]
    have step : TM0.step machine ⟨3,dropBlank r⟩ = some ⟨4,dropTape [] r⟩ := by
      rw [← dropBlank_move_right]; rfl
    exact stepsTo_cons _ step (stepsTo_zero _ _)
  | cons b l ih =>
    rw [dropTape_move_left]
    have step : TM0.step machine ⟨3,dropTape l (b::r)⟩ =
        some ⟨3,(dropTape l (b::r)).move Dir.left⟩ := rfl
    simpa using stepsTo_cons _ step (ih (b::r))

theorem erase (l : Tape) : (dropTape l [true]).write none = dropTape l [] := by
  simp only [dropTape,Turing.Tape.write_mk',ListBlank.tail_mk]
  apply congrArg (Turing.Tape.mk' (ListBlank.mk (l.map some)))
  exact Quotient.sound' (Or.inr ⟨1,by simp [default]⟩)

theorem run (x : Tape) : MachineOutputsInTime machine (tapeSymbols (x ++ [true]))
    (tapeSymbols x) (2*x.length+5) := by
  have move : TM0.step machine ⟨0,dropTape (true::x.reverse) []⟩ =
      some ⟨1,dropTape x.reverse [true]⟩ := by
    rw [← dropTape_move_left x.reverse true []]; rfl
  have del : TM0.step machine ⟨1,dropTape x.reverse [true]⟩ =
      some ⟨2,dropTape x.reverse []⟩ := by
    rw [← erase]; rfl
  have left : TM0.step machine ⟨2,dropTape x.reverse []⟩ =
      some ⟨3,(dropTape x.reverse []).move Dir.left⟩ := rfl
  have f := scan [] (x ++ [true])
  have g := stepsTo_cons _ move (stepsTo_cons _ del (stepsTo_cons _ left (back x.reverse [])))
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.append_nil,
    List.nil_append,List.cons_append] at f
  have w := stepsTo_trans _ f g
  simp only [List.reverse_reverse,List.append_nil,dropTape_start,List.length_reverse,
    List.length_append,List.length_cons,List.length_nil] at w
  exact ⟨4,_,by omega,w,rfl⟩

def tag (x : Tape) := x ++ [true]

noncomputable def remove (f : Tape → Tape) : TM0ComputableInPolyTime (tag ∘ f) f id where
  Λ := Fin 5
  M := machine
  S := Finset.univ
  supports := by simp [TM0.Supports]
  time := Polynomial.X + Polynomial.X + Polynomial.C 3
  outputsFun x := by
    rw [Polynomial.eval_add,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C]
    rw [Function.comp_apply, show (tag (f x)).length + (tag (f x)).length + 3 =
      2*(f x).length + 5 by simp [tag]; omega]
    exact run (f x)

end CubicHP.Machine.Trim
