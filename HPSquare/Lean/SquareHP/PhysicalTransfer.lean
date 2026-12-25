module

public import SquareHP.TestCircuits
public import CubicHP.SourceTransfer

/-! The actual maps at every APX task and rational request. This
    theorem certifies solution quality on arbitrary physical walks.
    The binary target and time bounds are separate obligations. -/
@[expose] public section
namespace SquareHP.Bridge
open CubicHP.BinarySource CubicHP.Machine CubicHP.Amplify CubicHP.Ratios

variable {T : Task} (A : T.Approximation) (H : Hardware T)

def ratio := ratioIso (Q threshold) 36 A.pos

def program (r : Factor) (x : T.Input) : Procedure Candidate :=
  fixedProgram (source A x) (H.family A r x)

theorem program_works (r : Factor) (x : T.Input) :
    Works (source A x) r (ratio A r) (program A H r x) :=
  amplified (source A x) (H.family A r x) A.pos r rfl
    (A.good x) (bounded A x) ((H.compiler A).exact r x)

theorem physical (r : Factor) (x : T.Input) (f : Fold (program A H r x).word) :
    let y := (program A H r x).solve f
    T.feasible x.val y = true ∧
      ((optimum (program A H r x).word : ℚ) ≤ (ratio A r).val * f.score →
        ∀ z, T.feasible x.val z = true →
          if T.maximize then (T.value x.val z : ℚ) ≤ r.val * T.value x.val y
          else (T.value x.val y : ℚ) ≤ r.val * T.value x.val z) :=
  ⟨(program_works A H r x).1 f,fun h => ((program_works A H r x).2 f h).2⟩

/-- Only the source task and its standard APX witness are inputs.
    A single choice of source hardware serves all requests. -/
theorem all_tasks (T : Task) (A : T.Approximation) :
    ∃ H : Hardware T, ∀ (r : Factor) (x : T.Input) (f : Fold (program A H r x).word),
      let y := (program A H r x).solve f
      T.feasible x.val y = true ∧
        ((optimum (program A H r x).word : ℚ) ≤ (ratio A r).val * f.score →
          ∀ z, T.feasible x.val z = true →
            if T.maximize then (T.value x.val z : ℚ) ≤ r.val * T.value x.val y
            else (T.value x.val y : ℚ) ≤ r.val * T.value x.val z) := by
  obtain ⟨H⟩ := hardware A
  exact ⟨H,physical A H⟩

end SquareHP.Bridge
