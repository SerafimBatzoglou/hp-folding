module

public import FccHP.StreamInput
public import FccHP.SourceMain

/-! Identify both reduction maps when the source approximation already meets the requested ratio. -/
@[expose] public section
namespace FccHP.Stream
open Scan Format Machine NPComplete.BoundedWhile NPComplete.RAMToTM
variable {u a : Data} {B r s i j n : ℕ} {σ τ υ : Store} {f : ℕ → ℕ} {p : Program}

open NPComplete.CookLevin Threshold Valuation

def hpph : Data := [true,false,false,true]

def fixed : Spec (fun _ => hpph) where
  x := .num 4
  y := .op .either (.op .eq (.reg 0) (.num 0)) (.op .eq (.reg 0) (.num 3))
  left := by decide
  right := by decide
  len _ _ := rfl
  atBit u a i h := by
    change i < 4 at h
    interval_cases i <;> rfl

theorem easyCircuit {b : ℕ} {R : ℚ} (h : 2 ≤ b) (v : 1 < R) (q : (b:ℚ) ≤ R)
    (t : Format.Source) (a : Data) :
    Format.letters (t.target h v) = hpph ∧ t.recover h v a = List.ofFn t.val.baseline := by
  have e : t.val.obj.compile t.val.mode t.val.baseline t.property.2 h v =
      ([.H,.P,.P,.H],fun _ => t.val.baseline) := by
    rw [Objective.compile,Objective.Presents.program,Problem.Plan.program,ite_eq_left q]
    rfl
  constructor
  · rw [Format.Source.target,Objective.word,e]; rfl
  rw [Format.Source.recover]
  split
  · rfl
  simp only [Objective.solve,e,ite_self]

variable {P : Source.Problem} (A : Source.Algorithm P) {R : ℚ} (v : 1 < R)

theorem loose (q : (A.b:ℚ) ≤ R) (h : P.valid u) (a : Data) :
    A.instanceMap v u = hpph ∧ A.solutionMap v u a = A.solve u := by
  have p : Format.validate (A.input u).pack = some (A.source h) :=
    (Format.validate_iff _ _).mpr rfl
  obtain ⟨x,y⟩ := easyCircuit A.lower v q (A.source h) a
  simp only [Source.Algorithm.instanceMap,Source.Algorithm.solutionMap,Format.instanceMap,
    Format.solutionMap,p,x,y]
  refine ⟨trivial,?_⟩
  change Source.Algorithm.restore (A.cap u) (List.ofFn (Source.pad (A.cap u) (A.solve u))) = _
  rw [Source.Algorithm.restore,Format.get_ofFn]
  obtain ⟨k,g,_⟩ := A.baseline u h
  exact Source.unpack_pad (A.bound u h _ _ g)

end FccHP.Stream
