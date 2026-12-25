module

public import NPComplete.CookLevin.Classes

/-! Binary input, objective and approximation computations on finite-support single-tape machines. -/
@[expose] public section
namespace CubicHP.Machine

open NPComplete.CookLevin
abbrev Tape := List Bool

def Poly {X Y : Type} (input : X → Tape) (output : Y → Tape) (f : X → Y) :=
  Nonempty (TM0ComputableInPolyTime input output f)
def Computes {X Y : Type} (input : X → Tape) (output : Y → Tape) (f : X → Y) :=
  Nonempty (TM0Computable input output f)

end CubicHP.Machine
