module

public import SquareHP.BinaryObjective
public import SquareHP.PhysicalTransfer

/-! One explicit binary HP word. Convert a binary answer by decoding
    a square walk, with a feasible fallback for any malformed answer. -/
@[expose] public section
namespace SquareHP.Binary
open CubicHP.BinarySource CubicHP.Threshold CubicHP.Ratios
open Bridge

def hp (s : Candidate) := instanceOf (word s)

def task : CubicHP.Machine.Task where
  valid _ := True
  feasible s := (hp s).feasible
  value s := (hp s).value
  maximize := true

def output (P : Procedure Candidate) := bits P.word

def solve (P : Procedure Candidate) (seed y : Candidate) :=
  match decode P.word y with
  | none => seed
  | some f => P.solve f

theorem program_valid {P : Procedure Candidate} {D : Instance Candidate}
    {r b : Factor} (h : Works D r b P) (base : D.feasible D.seed = true) (y : Candidate) :
    D.feasible (solve P D.seed y) = true := by
  unfold solve
  split
  · exact base
  exact h.1 _

theorem program_close {P : Procedure Candidate} {D : Instance Candidate}
    {r b : Factor} (h : Works D r b P) (y : Candidate) (ok : meets (hp (output P)) b y) :
    meets D r (solve P D.seed y) := by
  rw [hp,output,word_bits] at ok
  obtain ⟨f,hf⟩ := decoded ok.1
  rw [solve,hf]
  exact h.2 f ((performance b hf).mp ok)

theorem compare {s : Candidate} (r : Factor) (f : Fold (word s)) :
    meets (hp s) r (encode f) ↔ (optimum (word s) : ℚ) ≤ r.val*f.score := by
  rw [hp,performance r (roundtrip f),Bridge.near,preserves]

end SquareHP.Binary
