module

public import SquareHP.ReadPacking

/-! Instantiate the abstract point tests on a decoded physical walk. -/
@[expose] public section
namespace SquareHP.Binary.IO
open CubicHP.Machine CubicHP.Machine.Stack Rails CubicHP.BinarySource
variable {U R : Type} {k : U → R} {x : U → Tape}

variable {A : U → Instance} {y : U → Candidate} {f : ∀ u, Fold (A u).word}

def scene (B : Instance) (g : Fold B.word) : Scene :=
  ⟨B.stock.len,B.stock.rad,B.centers g,B.axes g,B.stock.Q,B.s.unitZ,B.error⟩

theorem Described.Q (d : Described k x A) : Signed k x (fun u => (A u).stock.Q) :=
  d.total.add ((Signed.const k x 4000).mul d.size.unit)

theorem Reading.observed (d : Reading k x A y f) : Observed k x (fun u => scene (A u) (f u)) := by
  unfold scene
  refine ⟨d.data.Q,d.data.size.unit,d.data.error,?_,?_⟩
  · intro V g z i src a
    dsimp only
    have h := d.take g src
    exact ⟨h.data.len a,h.axes a⟩
  intro V g z i j src a b
  dsimp only
  have h := d.take g src
  exact ⟨h.data.rad a b,h.centers a b⟩

end SquareHP.Binary.IO
