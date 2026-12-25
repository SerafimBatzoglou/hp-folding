module
public import TriAPX.PackedTime

/-! The family used by the binary PTAS reduction. For each threshold
apply the verified circuit and amplifier machines, then expand each
signed clause into its seven sorted clauses. -/
@[expose] public section
namespace TriAPX.Transfer
open CubicHP.Machine CubicHP.Machine.Stack CubicHP.Ratios Source.Ternary
variable {T : Task} (A : T.Approximation) (H : Hardware T)

def tests (z : Factor × T.Input) :=
  Source.Family.batch (positive A z.1) (H.family A z.1 z.2)

theorem familyTime : Program.BatchTime Prod.fst (given T.enc) (tests A H) := by
  have s := Fast.refl Prod.fst (given T.enc)
  refine ⟨levels_call A.B s.first,fun r => ⟨levels A r,?_⟩,?_⟩
  · intro u e
    exact le_of_eq (congrArg (levels A) e)
  intro W f y j src idx
  let pin := fun w => (⟨(f w).1,(f w).2,j w⟩ : Pins.Input A)
  exact (src.first.pair (src.second.pair idx)).trans
    (Fast.pull (Source.Packet.write (Pins.signed A H)) pin)

theorem packed : Program.Ready Prod.fst (given T.enc)
    (fun z => (gap.pack (tests A H z)).all) :=
  (familyTime A H).ready gap

end TriAPX.Transfer
