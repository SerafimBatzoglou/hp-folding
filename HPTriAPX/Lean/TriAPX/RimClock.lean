module
public import TriAPX.RimPaths

/-! Match every non-marker connector to the generated guard clock. -/
@[expose] public section
namespace TriAPX.Patch.Dimensions
variable (P : Dimensions) (n : ℕ)

theorem farLen : P.farWall.len = (P.anchors.schedule n).Y₂ :=
  P.farSide.length.trans (((P.anchors.timing n).gap.read P.k).2.2.2.2.2.1.symm)

theorem incomingClock : P.incoming.path.len = ((P.anchors.schedule n).p : ℤ) :=
  P.incomingLen.trans (((P.anchors.timing n).gap.read P.k).1.symm)

theorem overheadClock :
    ((P.anchors.schedule n).p : ℤ)+((text 2 P.k).s : ℤ)+P.overpass.path.len =
      (P.anchors.schedule n).a := by
  rw [P.overpassLen]
  exact ((P.anchors.timing n).gap.read P.k).2.1.symm

theorem outgoingClock :
    ((P.anchors.schedule n).br : ℤ)+((text 1 P.k).s : ℤ)+P.outgoing.path.len =
      (P.anchors.schedule n).s := by
  rw [P.outgoingLen]
  exact ((P.anchors.timing n).gap.read P.k).2.2.2.2.2.2.symm

theorem farClock :
    ((P.anchors.schedule n).pr : ℤ)+((text 2 P.k).s : ℤ)+P.farWall.len =
      (P.anchors.schedule n).br := by
  rw [P.farLen,Schedule.Y₂,Int.natCast_add,add_sub_cancel]

end TriAPX.Patch.Dimensions
