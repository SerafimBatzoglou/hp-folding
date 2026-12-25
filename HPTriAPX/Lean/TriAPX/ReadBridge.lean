module
public import TriAPX.VariableColumn

/-! Reduce the time proof to two families of fixed marker addresses.
The only fold-dependent input needed is access to its positions. -/
@[expose] public section
namespace TriAPX.Program
open CubicHP.Machine CubicHP.Machine.Stack CubicHP.Amplify Patch Finset Formula

def FrameTimes := ∀ {U R : Type} {k : U → R} {x : U → Tape} {A : U → Single},
  Drawing k x A → Reference k x (fun u => (A u).clock.data.plan)

def GateTimes := ∀ {U R : Type} {k : U → R} {x : U → Tape} {A : U → Single},
  Drawing k x A → ∀ j : ∀ u, Fin (A u).P.N, Count k x (fun u => (j u).val) →
    GateQuery k x (fun u => (A u).U.item ((A u).gate (j u)))

theorem decode_of_times (m : FrameTimes) (d : GateTimes) : Binary.DecoderTime := by
  intro U R k x A f h p W g z j src idx
  have b := h.pull src
  have t := b.varIndex j idx
  have v := d b (fun w => (A (g w)).variableIndex (j w)) t
  have e : Observation (fun w => k (g w)) z (fun w => f (g w)) :=
    ⟨b.write,p.pull src⟩
  exact (m b).bit (X := fun w => Single.Clock.table (A (g w)) (A (g w)).U)
    e j v (b.axis j idx)

theorem of_times (m : FrameTimes) (d : GateTimes) : Binary.APXHard :=
  Binary.of_decoder (decode_of_times m d)

end TriAPX.Program
