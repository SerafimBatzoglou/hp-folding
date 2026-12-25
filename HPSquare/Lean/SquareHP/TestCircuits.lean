module

public import SquareHP.BatchProcedure
public import CubicHP.CircuitTransfer

/-! Discharge the perfect-packing and witness contract at each threshold
    using the fixed, verified proximity amplifier and graph construction. -/
@[expose] public section
namespace SquareHP.Bridge
open CubicHP CubicHP.Threshold CubicHP.BinarySource CubicHP.Amplify CubicHP.Ratios
variable {n J R C : ℕ} (M : Amplifier R C)
  (I : Instance Candidate) (c : Fin J → Circuit (bits n))

def compiled : Procedure Candidate :=
  procedure I (parts M c) (retrieve M c) (Q R)

theorem circuits {B : ℕ} (pb : 0 < B) (x : Factor) (j : J = tests B (precision B x))
    (seed : I.ratio B 1 I.seed) (bound : Bounded I n)
    (ok : Represents c I (precision B x+1) (precision B x)) :
    Works I x (ratioIso (Q R) 36 pb x) (compiled M I c) :=
  guarantee I (parts M c) (retrieve M c) pb (Q R) x j seed
    (threshold_source M c I bound ok)

def fixedProgram : Procedure Candidate := compiled CubicHP.Normalize.amplifier I c

theorem amplified {B : ℕ} (pb : 0 < B) (x : Factor) (j : J = tests B (precision B x))
    (seed : I.ratio B 1 I.seed) (bound : Bounded I n)
    (ok : Represents c I (precision B x+1) (precision B x)) :
    Works I x (ratioIso (Q threshold) 36 pb x) (fixedProgram I c) :=
  circuits CubicHP.Normalize.amplifier I c pb x j seed bound ok

end SquareHP.Bridge
