module

public import SquareHP.PlaneFold
public import SquareHP.RequestedRatio

/-! A finite square-walk verifier. Accept exactly the companion
    bit strings whose entire reconstructed walk has third coordinate zero. -/
@[expose] public section
namespace SquareHP.Binary
open CubicHP.BinarySource
variable {w : Word}

def encode (f : Fold w) : Candidate := CubicHP.Direction.encode (raise f)

def decode (w : Word) (x : Candidate) : Option (Fold w) := do
  let g ← CubicHP.Direction.decode (liftWord w) x
  if h : Flat g then some (lower g h) else none

theorem flat_canonical {v : CubicHP.Word} {f : CubicHP.Fold v} (h : Flat f) :
    Flat (CubicHP.Direction.canonical f) := by
  intro i
  have o : (CubicHP.Direction.origin f).2.2 = 0 := by
    unfold CubicHP.Direction.origin
    split
    · exact h _
    rfl
  change (CubicHP.Direction.coords v (CubicHP.Direction.moves f) i).2.2 = 0
  rw [CubicHP.Direction.shifted,Prod.snd_sub,Prod.snd_sub,h,o,sub_zero]

def normalized (f : Fold w) : Fold w :=
  lower (CubicHP.Direction.canonical (raise f)) (flat_canonical (flat_raise f))

theorem roundtrip (f : Fold w) : decode w (encode f) = some (normalized f) := by
  simp only [decode,encode,CubicHP.Direction.recovers,Option.bind_eq_bind,Option.bind_some]
  rw [dite_eq_left (flat_canonical (flat_raise f))]
  rfl

theorem preserves (f : Fold w) : (normalized f).score = f.score := by
  rw [normalized,lower_score,CubicHP.Direction.preserves,raise_score]

theorem success {x : Candidate} {f : Fold w} (d : decode w x = some f) :
    ∃ g, CubicHP.Direction.decode (liftWord w) x = some g ∧ ∃ e : Flat g, f = lower g e := by
  cases eq : CubicHP.Direction.decode (liftWord w) x with
  | none => simp [decode,eq] at d
  | some g =>
    refine ⟨g,rfl,?_⟩
    simp only [decode,eq,Option.bind_eq_bind,Option.bind_some] at d
    split at d
    · exact ⟨‹_›,(Option.some.inj d).symm⟩
    contradiction

theorem size {x : Candidate} {f : Fold w} (d : decode w x = some f) :
    x.length = 3*(w.length-1) := by
  obtain ⟨_,h,_⟩ := success d
  rw [CubicHP.Direction.feasible_size h,lift_length]

end SquareHP.Binary
