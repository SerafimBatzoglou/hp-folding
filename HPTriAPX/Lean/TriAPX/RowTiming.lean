module
public import TriAPX.RowProgram

/-! Recover both decoder equations from the computed starts
and the input row lengths of a rail. -/
@[expose] public section
namespace TriAPX.Patch.Dimensions.Program
variable {P : Dimensions} {C : P.D.Catalog} (B : P.Program C)
    {S : P.Rail} (eq : S.rowLen B.t = B.len)

include eq in
theorem slot (i : Fin B.n) : S.Slot (B.start S i) (B.start S i+B.width i) := by
  have := B.fits S i
  exact Or.inr ⟨B.t,B.time,this.1.le,by rw [eq]; exact this.2.le⟩

variable (U : S.J.Disks C) (place : ∀ i, (U.first (B.x i) : ℤ) = B.start S i)
include eq place

theorem recorded (i : Fin B.n) :
    B.r.start U (B.x i) = B.r.L S.J+B.offset i ∧
    B.r.stop U (B.x i) = B.r.L S.J+B.offset i+B.width i := by
  have f : B.r.L S.J = if B.r.forward then -(S.rowBase B.t+S.rowLen B.t)
      else S.rowBase B.t := (S.endpoints B.r).1
  rw [eq] at f
  unfold Lane.start Lane.stop
  rw [place,f,start,width]
  split <;> omega

theorem atCell (i : Fin B.n) : B.r.AtCell U B.x i (B.j i) := by
  rw [Lane.AtCell,(B.recorded eq U place i).1,add_sub_cancel_left]
  rfl

theorem lengths : B.r.Lengths U B.x := by
  have elapsed : B.r.R S.J - B.r.L S.J = B.len := (S.elapsed B.r).trans eq
  have := B.positive
  refine ⟨?_,by omega,elapsed⟩
  intro i
  rw [(B.recorded eq U place i).1,(B.recorded eq U place i).2]
  have := B.inside i
  omega

end TriAPX.Patch.Dimensions.Program
