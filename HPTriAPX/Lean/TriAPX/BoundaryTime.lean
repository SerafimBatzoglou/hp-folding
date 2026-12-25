module
public import TriAPX.ReadBridge

/-! Translate the six scheduled intervals into the actual padded
word. Their endpoints include the entire marker blocks. -/
@[expose] public section
namespace TriAPX.Program
open CubicHP.Machine CubicHP.Machine.Stack CubicHP.Amplify Patch Finset Formula
variable {U R : Type} {k : U → R} {x : U → Tape} {n : U → ℕ}
  {α : U → Type} [∀ u, Fintype (α u)] {B : ∀ u, Triples (α u)}
  {M : ∀ u, Schedule (n u)} {L : ∀ u, (M u).Placed (B u)}

theorem bounds (s : Rows.Times k x M)
    (start : Count k x (fun u => (L u).I.lo.val)) (d : Fin 3) (t : Bool) :
    Limits k x (fun u => ((L u).row d t).segment) :=
  ⟨(start.add (s.start d t)).congr fun u => ((L u).times d t).1.symm,
    (start.add (s.finish d t)).congr fun u => ((L u).times d t).2.symm⟩

theorem boundaryTime (s : Rows.Times k x M)
    (start : Count k x (fun u => (L u).I.lo.val)) (d : Fin 3) :
    BoundaryQuery k x (fun u => ((L u).bank d).pair) :=
  ⟨bounds (L := L) s start d false,bounds (L := L) s start d true⟩

namespace Drawing
variable {U V R : Type} {k : U → R} {x : U → Tape} {A : U → Single}
  (h : Drawing k x A)
include h

theorem padding : Count k x (fun u => (A u).U.valid.host.spelling.pad) :=
  let c := h.clock
  (Scan.host (fun u => (A u).P.frameScale) (fun u => (A u).rail.J.T)
    (fun u => (A u).C) (fun u => (A u).U.layout) (fun u => (A u).U.valid)
    c.frames c.patch c.anchors c.disks).pad

theorem launch :
    Count k x (fun u => ((A u).U.valid.space.placed (A u).P.frameScale).I.lo.val) := by
  apply (h.padding.add h.clock.frames.span).congr
  intro u
  rw [(A u).U.valid.space.offset]
  rfl

theorem reference : Reference k x (fun u => (A u).clock.data.plan) := by
  have t := h.inventory.sizes
  have p := t.rowsAt h.inventory.rail.finish.pos
  have r := boundaryTime (M := fun u => (A u).rail.J.M)
    (L := fun u => (A u).U.valid.space.placed (A u).P.frameScale) p h.launch
  exact ⟨t.guard,t.tolerance,t.radius,t.large,r 0,r 1,r 2⟩

end Drawing

theorem frameTimes : FrameTimes := fun h => h.reference

end TriAPX.Program
