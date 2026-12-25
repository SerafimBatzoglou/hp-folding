module

public import HP3D.Paper
public import HP3D.StripFlexAfter1

/-! A polynomial-time three-quarter approximation for every finite linear HP word
on the twelve-neighbor face-centered cubic lattice. -/
@[expose] public section
namespace HP3D
open FccHP NPComplete.CookLevin

/-- The all-length theorem. All strip certificates are discharged. -/
theorem three_quarters : ThreeQuarters :=
  Profile.Runs.Strip.Detour.Library.Flex.Packed.after_1

/-- One solver outputs the full step sequence and meets the bound against
every competing self-avoiding fold, including when the optimal score is zero. -/
theorem three_quarters_against_all :
    ∃ solve : (w : Word) → Fold w,
      Nonempty (TM0ComputableInPolyTime letters id (fun w => output (solve w))) ∧
      ∀ (w : Word) (other : Fold w), 3 * other.score ≤ 4 * (solve w).score :=
  three_quarters

/-- Equivalently, the comparison holds against the attained optimum. -/
theorem three_quarters_optimum :
    ∃ solve : (w : Word) → Fold w, Timed solve ∧
      ∀ w, 3 * optimum w ≤ 4 * (solve w).score :=
  against_optimum.mp three_quarters

/-- The same guarantee in coordinates, with an explicit finite state type,
a single polynomial and the contents of the tape at halt. -/
theorem three_quarters_machine : Paper.Statement :=
  Paper.statement_iff.mpr three_quarters

end HP3D
