module
public import TriAPX.InsertQuery

/-! Find each endpoint by its ordinal in the eight-marker insertion. -/
@[expose] public section
namespace TriAPX.Program
open CubicHP.Machine CubicHP.Machine.Stack CubicHP.Amplify Patch Finset Formula
open Slots Eight

namespace InsertTime
variable {U V R : Type} {k : U → R} {x : U → Tape} {α : U → Type} [∀ u, Fintype (α u)]
    {B : ∀ u, Triples (α u)} {T : U → ℤ} {A : ∀ u, Outer 1 (T u)}
    {I : ∀ u, (A u).slideText.Insert (B u)} (h : InsertTime k x I)
include h

theorem address (j : Fin 4) (t : Bool) :
    Count k x (fun u => ((I u).mark (owner (visit (I u).rev j t))).val) := by
  have r := (Selects.bit h.rev).value (fun v => Eight.rank v (visit v j t))
  apply Count.locate (fun u => Numbering.fin (B u).word.length)
    (fun u => (I u).mark (owner (visit (I u).rev j t))) h.len
  intro W g y i src idx
  have p := h.pull src
  have e := (p.marker i idx).and (Check.eq (p.before i idx) (Pins.count_from r src))
  exact e.bit fun w => decide_eq_true_iff.trans
    (Visits.locate (I (g w)) (i w) (visit (I (g w)).rev j t)).symm

theorem gate : GateQuery k x (fun u => (A u).item (I u)) :=
  ⟨fun j => h.address j false, fun j => h.address j true⟩

end InsertTime
end TriAPX.Program
