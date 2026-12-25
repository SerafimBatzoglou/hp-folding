module

public import CubicHP.MachineMaps

/-! The correctness and polynomial output length of the maps from threshold circuit families. -/
@[expose] public section
namespace CubicHP.Machine

open Threshold BinarySource Ratios Amplify
variable {T : Task} (A : T.Approximation)

def length (x : T.Input) := A.bound.eval x.val.length
def source (x : T.Input) := T.instanceAt x (A.seed x)
def levels (r : Factor) := tests A.B (precision A.B r)
abbrev Program (r : Factor) (x : T.Input) :=
  Fin (levels A r) → Circuit (bits (length A x))

theorem bounded (x : T.Input) : Bounded (source A x) (length A x) :=
  A.short x

structure Compiler where
  program : ∀ r x, Program A r x
  exact : ∀ r x, Represents (program r x) (source A x)
    (precision A.B r+1) (precision A.B r)
  limit : Factor → Polynomial ℕ
  gates : ∀ r x j, ((program r x) j).gates ≤ (limit r).eval x.val.length

namespace Compiler
variable {A} (C : Compiler A)

def maps : Maps T where
  ratio := ratioIso (Q threshold) 36 A.pos
  target r x := Direction.target (C.program r x)
  solution r x := Direction.solution (C.program r x) (source A x)

theorem correct : C.maps.Correct := by
  have h (r : Factor) (x : T.Input) :=
    Direction.guarantee A.B A.pos r (source A x) (length A x) (C.program r x)
      (A.good x) (bounded A x) (C.exact r x)
  exact ⟨fun r x y _ => (h r x).1 y,fun r x y hy => (h r x).2 y hy⟩

noncomputable def wordPoly (r : Factor) :=
  (TransferSize.outputBound (levels A r)).comp (C.limit r)

theorem word_size (r : Factor) (x : T.Input) :
    (C.maps.target r x).length ≤ (C.wordPoly r).eval x.val.length := by
  rw [wordPoly,Polynomial.eval_comp]
  exact TransferSize.polynomial_length _ _ _ (C.program r x) (C.gates r x)

theorem witness_size (r : Factor) (x : T.Input) :
    Bounded (Direction.hp (C.maps.target r x)) (3*(C.wordPoly r).eval x.val.length) := by
  rw [wordPoly,Polynomial.eval_comp]
  exact TransferSize.polynomial_witness _ _ _ (C.program r x) (C.gates r x)

end Compiler

end CubicHP.Machine
