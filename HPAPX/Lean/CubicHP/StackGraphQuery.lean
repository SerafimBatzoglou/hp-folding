module

public import CubicHP.StackPatchReduction

/-! Pass the selected triple indices to the matching decoder, retaining the source input. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Patches

open NPComplete.CookLevin Amplify

def cover (p : Problem) : Patch.Covered (Triples.build p).atRow :=
  Clause.covered (Clause.cycle (Forms.reduced p))

def build (p : Problem) := Graphs.make (Triples.build p) (cover p)
abbrev Mask (p : Problem) := Selection (Triples.build p)
def extract (p : Problem) (m : Mask p) : Triples.Selection p :=
  Patch.selected (Triples.build p).atRow m

abbrev Packed {U : Type} (p : U → Problem) := (u : U) × Mask (p u)
def packedBits {U : Type} (x : U → Tape) (p : U → Problem) (q : Packed p) :=
  pairBits (x q.1) (Graphs.triangles q.2)

def unpack {U : Type} (p : U → Problem) (q : Packed p) : Triples.Selected p :=
  ⟨q.1,extract (p q.1) q.2⟩

variable {U R : Type} {k : U → R} {x : U → Tape} {p : U → Problem}

theorem readSelection {W : Type} {d : U → Triples.Data}
    (h : Triples.Emits k x d) (f : W → U) {z : W → Tape}
    (m : ∀ w, Selection (d (f w)))
    (r : Fast (fun w => k (f w)) z (fun w => pairBits (x (f w)) (Graphs.triangles (m w)))) :
    Fast (fun w => k (f w)) z (fun w => pairBits (x (f w))
      (marks (Patch.selected (d (f w)).atRow (m w)))) := by
  have s := r.first.trans (Fast.pull h f)
  exact r.first.pair (choose (d := fun w => d (f w)) (p := m) s r.second)

theorem withGraph (h : Triples.Emits k x (fun u => Triples.build (p u)))
    {b : Triples.Selected p → Tape}
    (a : Fast (fun q => k q.1) (Triples.selectionBits x p) b) :
    Fast (fun q => k q.1) (packedBits x p) (fun q => b (unpack p q)) := by
  have r := Fast.refl (fun q : Packed p => k q.1) (packedBits x p)
  have v : Fast (fun q => k q.1) (packedBits x p)
      (fun q => Triples.selectionBits x p (unpack p q)) :=
    readSelection (W := Packed p) h (fun q => q.1) (fun q => q.2) r
  exact v.trans (a.pull (unpack p))

end CubicHP.Machine.Stack.Patches
