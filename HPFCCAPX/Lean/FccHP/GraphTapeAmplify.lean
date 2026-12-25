module

public import FccHP.GraphTapeBound

/-! Reduce the complete amplification time proof to one uniform round on explicitly encoded graphs. -/
@[expose] public section
namespace FccHP.GraphTape
open Iterate Materialize NPComplete.CookLevin
open Format (Data Field unary rows finite)
variable {N v m n t : ℕ}

noncomputable def process (p : 0 < t) : Orbit.Process Seed where
  rounds := Seed.rounds
  data := fun s => s.payload t
  space := Seed.space t
  size s _ h := s.fits p h.le

def update (t : ℕ) (f : Data → Data) :=
  ∀ (n : ℕ) (B : System n), 0 < n → n ≤ B.tests → f (encode B) = encode (B.step t)

theorem ready (p : 0 < t) {f : Data → Data} (e : update t f) :
    (process p).updates f := by
  intro s i _
  change f (encode (s.initial.run t i)) = encode (s.initial.run t (i+1))
  rw [System.run]
  exact e s.n (s.initial.run t i) s.positive (run_size s.positive s.enough p i).1

theorem stored (s : Seed) (t i : ℕ) :
    s.payload t i = encode (load (Materialize.run s.initial t i)) := by
  rw [run_eq]
  rfl

theorem amplify (p : 0 < t) {f : Data → Data}
    (tm : TM0ComputableInPolyTime id id f) (e : update t f) :
    Nonempty (TM0ComputableInPolyTime Seed.start id
      (fun s => encode (Materialize.amplify s.initial t))) := by
  obtain ⟨m⟩ := (process p).iterate tm (ready p e)
  exact ⟨Keep.retype m id (fun _ => rfl) (fun s => stored s t s.rounds)⟩
end FccHP.GraphTape
