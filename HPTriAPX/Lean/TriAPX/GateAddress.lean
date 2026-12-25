module
public import TriAPX.EndpointTime

/-! Instantiate the marker searches using the very same local text,
padding, start and reversal as in the binary word generator. -/
@[expose] public section
namespace TriAPX.Program
open CubicHP.Machine CubicHP.Machine.Stack CubicHP.Amplify Patch Finset Formula

namespace Drawing
variable {U V R : Type} {k : U → R} {x : U → Tape} {A : U → Single}
  (h : Drawing k x A)
include h

theorem insertTime (j : ∀ u, (A u).C.Id) (a : Count k x (fun u => (j u).2.val)) :
    InsertTime k x (fun u => (A u).U.allDisks.series.entry (j u).1 (j u).2) := by
  have c := h.clock
  have b : Letters k x (fun u => (A u).word) := h.write
  obtain ⟨d,t,s⟩ := c.disks.read U id x j (.refl _ _) a
  exact ⟨h.padding,b.length,c.frames.span.add d,t,s⟩

theorem gateQuery (j : ∀ u, Fin (A u).P.N) (a : Count k x (fun u => (j u).val)) :
    GateQuery k x (fun u => (A u).U.item ((A u).gate (j u))) :=
  (h.insertTime (fun u => (A u).gate (j u)) (h.inventory.gateIndex (j := j) a)).gate

end Drawing

theorem gateTimes : GateTimes := fun h => h.gateQuery

theorem decoderTime : Binary.DecoderTime := decode_of_times frameTimes gateTimes

end TriAPX.Program
