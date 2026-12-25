module

public import FccHP.StreamMachine

/-! Use the same compiler for unpaired inputs. One move left and one write create the empty first component. -/
@[expose] public section
namespace FccHP.Stream
open Scan Format Machine NPComplete.BoundedWhile NPComplete.RAMToTM
variable {u a : Data} {B r s i j n : ℕ} {σ τ υ : Store} {f : ℕ → ℕ} {p : Program}

open Turing TM0 NPComplete.CookLevin
open NPComplete.CookLevin.TM2to1 (StepsTo stepsTo_zero stepsTo_cons)
open Finish (Phase)

def addPrefix : TM0.Machine (Option Bool) Phase
  | .seek, _ => some (.test,.move .left)
  | .test, _ => some (.stop,.write (some false))
  | _, _ => none

noncomputable def single : TM0ComputableInPolyTime id pair (fun w => ([],w)) where
  Λ := Phase
  M := addPrefix
  S := Finset.univ
  supports := ⟨Finset.mem_univ _,fun _ _ => Finset.mem_univ _⟩
  time := 2
  outputsFun w := by
    refine ⟨.stop,2,by simp,?_,by rfl⟩
    change StepsTo (step addPrefix) ⟨.seek,Tape.mk₁ (tapeSymbols w)⟩
      ⟨.stop,Tape.mk₁ (tapeSymbols (false::w))⟩ 2
    rw [← dropTape_start,← dropTape_start]
    have p : step addPrefix ⟨.seek,dropTape [] w⟩ = some ⟨.test,dropBlank w⟩ := by
      simp [step,addPrefix,dropTape_empty_move_left]
    have q : step addPrefix ⟨.test,dropBlank w⟩ = some ⟨.stop,dropTape [] (false::w)⟩ := by
      simp [step,addPrefix,dropTape,dropBlank,Tape.write_mk']
    exact stepsTo_cons _ p (stepsTo_cons _ q (stepsTo_zero _ _))

noncomputable def Spec.unary {g : Data × Data → Data} (d : Spec g) :
    TM0ComputableInPolyTime id id (fun w => g ([],w)) := single.comp d.machine

def first : Spec (fun x => x.1) where
  x := .len false
  y := .bit false (.reg 0)
  left := by decide
  right := by decide
  len _ _ := rfl
  atBit _ _ _ _ := rfl

def second : Spec (fun x => x.2) where
  x := .len true
  y := .bit true (.reg 0)
  left := by decide
  right := by decide
  len _ _ := rfl
  atBit _ _ _ _ := rfl

end FccHP.Stream
