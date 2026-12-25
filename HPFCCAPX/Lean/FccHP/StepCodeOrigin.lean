module

public import FccHP.StepCodeMoves

/-! Every unrestricted fold is represented up to translation, preserving the nonconsecutive contact score. -/
@[expose] public section
namespace FccHP.StepCode
open Protect
variable {w : Word} {n : ℕ}

def record (f : Fold w) : Steps w := fun i =>
  label (f.pos ⟨i.val+1,by omega⟩ - f.pos ⟨i.val,by omega⟩)

theorem translate (f : Fold w) (i : Idx w) :
    trace (record f) i.val = f.pos i - f.coord 0 := by
  obtain ⟨j,h⟩ := i
  induction j with
  | zero => simp [trace,Fold.coord,h]
  | succ k ih =>
    have adj := f.step ⟨k,by omega⟩ ⟨k+1,h⟩ rfl
    change trace (record f) (k+1) = _
    rw [trace,dite_eq_left (by omega : k < w.length-1),ih (by omega),record,code_ok _ adj]
    abel

theorem valid (f : Fold w) : Valid (record f) := by
  constructor
  · intro i
    rw [translate]
    have a := f.lattice i
    have p : 0 < w.length := Nat.zero_lt_of_lt i.isLt
    have b := f.lattice ⟨0,p⟩
    simp only [Fold.coord,dite_eq_left p,OnFCC,Prod.fst_sub,Prod.snd_sub] at *
    omega
  constructor
  · intro i j e
    rw [translate,translate] at e
    exact f.unique (sub_left_inj.mp e)
  intro i j h
  rw [translate,translate,Adj,sub_sub_sub_cancel_right]
  exact f.step i j h

theorem score (f : Fold w) : (walk (record f) (valid f)).score = f.score := by
  unfold Fold.score
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg Finset.card
  ext j
  simp [walk,translate,Adj,sub_sub_sub_cancel_right]
end FccHP.StepCode
