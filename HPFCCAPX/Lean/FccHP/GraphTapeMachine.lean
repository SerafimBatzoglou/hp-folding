module

public import FccHP.HalveHeader

/-! No time bound, counter, or amplification depth is supplied with the binary graph. The only required subroutine is one uniform graph step. -/
@[expose] public section
namespace FccHP.GraphTape
open Iterate Materialize NPComplete.CookLevin
open Format (Data Field unary rows finite)
variable {N v m n t : ℕ}

def input (s : Seed) := encode s.initial

def output (t : ℕ) (s : Seed) := encode (s.initial.amplified t)

theorem prepare : Nonempty (TM0ComputableInPolyTime input Seed.start id) := by
  obtain ⟨h⟩ := Halve.start
  exact ⟨Keep.retype h input (fun _ => rfl) Halve.attach_eq⟩

theorem machine (p : 0 < t) {f : Data → Data}
    (tm : TM0ComputableInPolyTime id id f) (e : update t f) :
    Nonempty (TM0ComputableInPolyTime input id (output t)) := by
  obtain ⟨init⟩ := prepare
  obtain ⟨m⟩ := amplify p tm e
  refine ⟨Keep.retype (init.comp m) id (fun _ => rfl) ?_⟩
  intro s
  change encode (Materialize.amplify s.initial t) = _
  rw [Materialize.amplify_eq]
  rfl
end FccHP.GraphTape
