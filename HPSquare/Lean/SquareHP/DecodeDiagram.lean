module

public import SquareHP.ResolveCovers

/-! No assignment witness is needed. The output is determined by
    the labelled projections, the discarded set and the trim. -/
@[expose] public section
namespace SquareHP.Strip.Diagram
open Frames Occupancy
variable {ι : Type} [LinearOrder ι] (X : Diagram ι)

def decode := readout X.F X.T X.C X.D X.span X.a (Frames.home X.F X.D X.span X.a)

variable {X} (G : X.Valid)
include G

theorem Valid.matching : Matching X.F X.triple X.decode := G.rules.place.matching

theorem Valid.recover {q : ℕ} (tokens : X.T.card = 3*q) (covers : X.C.card+q = X.F.card)
    (trim : 2*X.e+2*X.a*X.F.card ≤ X.Z) (length : 0 ≤ X.Q) :
    Matching X.F X.triple X.decode ∧ q ≤ X.decode.card + 338 + 60*X.D.card :=
  recovery G.packed G.frames G.smalls G.types tokens covers G.pos G.small G.large trim length
    G.rules.place

theorem Valid.score {q s : ℕ} (tokens : X.T.card = 3*q) (covers : X.C.card+q = X.F.card)
    (trim : 2*X.e+2*X.a*X.F.card ≤ X.Z) (length : 0 ≤ X.Q)
    (loss : X.D.card*3 ≤ 400*s+3*66690) :
    Matching X.F X.triple X.decode ∧ q ≤ X.decode.card + 8000*s + 4001738 := by
  obtain ⟨m,c⟩ := G.recover tokens covers trim length
  exact ⟨m,by omega⟩

end SquareHP.Strip.Diagram
