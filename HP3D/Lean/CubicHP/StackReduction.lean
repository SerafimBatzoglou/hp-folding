module

public import CubicHP.StackFast

/-! Prepend a fixed string. -/
@[expose] public section
namespace CubicHP.Machine.Stack

open NPComplete.CookLevin Polynomial

def prepend : Tape → Code
  | [] => .skip
  | b::x => prepend x ;;ₛ .put .data b

theorem prepend_run (x y : Tape) :
    Acts (prepend x) y (x ++ y) (2*x.length+1) := by
  induction x with
  | nil => exact Acts.skip _
  | cons b x ih =>
    have h : Acts (.put .data b) (x ++ y) (b :: (x ++ y)) 1 :=
      fun f => ⟨1,le_rfl,put_data _ _ f _ _⟩
    rw [List.length_cons,show 2*(x.length+1)+1 = 2*x.length+1+1+1 by omega]
    exact ih.seq h

end CubicHP.Machine.Stack
