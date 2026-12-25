module
public import TriAPX.VerifierCircuit

/-! Specialize uniform threshold generators and the direct amplifier
to a constant request. Keep the original input encoding throughout. -/
@[expose] public section
namespace TriAPX.Decision.Verifier
open CubicHP.Machine CubicHP.Machine.Stack CubicHP.Amplify
variable {α : Type} {enc : α → Tape} {L : α → Prop} (V : Verifier enc L)
  (H : Hardware V.task)

noncomputable section

def pin (x : α) : Pins.Input V.algorithm := ⟨fixed,V.input x,V.index⟩

theorem prepare : Fast (fun _ => fixed) enc (fun x => Pins.payload V.algorithm (V.pin x)) := by
  have a : Fast (fun _ => fixed) enc (fun x => V.task.enc (V.input x)) :=
    (Fast.refl _ _).congr fun x => (V.encodes x).symm
  exact (Fast.const _ _ (request fixed)).pair (a.pair (Fast.const _ _ (unary 1)))

theorem generate : Poly enc problemBits (V.problem H) :=
  Fast.poly fixed (V.prepare.trans (Fast.pull (Pins.supply V.algorithm H) V.pin))

def expanded (x : α) := (Source.Ternary.stage (V.problem H x)).out

theorem supply : Supplies (fun _ => fixed) enc (V.expanded H) :=
  V.prepare.trans (Fast.pull (Pins.amplified_fast V.algorithm H Rounds.step) V.pin)

theorem amplify : Poly enc problemBits (V.expanded H) := Fast.poly fixed (V.supply H)

theorem signed : Forms.Ready (fun _ => fixed) enc
    (fun x => Forms.reduced (V.expanded H x)) :=
  (Forms.clauses (V.supply H)).split

theorem limited : Poly enc problemBits (fun x => (Forms.convert (V.expanded H x)).out) :=
  Fast.poly fixed (V.signed H).supply

end
end TriAPX.Decision.Verifier
