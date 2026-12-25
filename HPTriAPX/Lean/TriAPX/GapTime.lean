module
public import TriAPX.PatchTime

/-! The six patch offsets use only the incoming lengths and the
completed sweep length. The latter is computed by its area identity. -/
@[expose] public section
namespace TriAPX.Program
open CubicHP.Machine CubicHP.Machine.Stack Patch
variable {U R : Type} {k : U → R} {x : U → Tape} {n : U → ℕ}

theorem Rows.schedule {G : U → Gaps} (size : Count k x n)
    (lead : Signed k x (fun u => (G u).lead)) (above : Signed k x (fun u => (G u).above))
    (right : Signed k x (fun u => (G u).X)) (gap : Signed k x (fun u => (G u).G))
    (first : Signed k x (fun u => (G u).Y₁)) (last : Signed k x (fun u => (G u).Y₂)) :
    Times k x (fun u => (G u).clock (n u)) := by
  have a := (lead.pos.add (stop 2 size)).add above.pos
  have b := (a.add (stop 0 size)).add right.pos
  have c := (b.add (stop 1 size)).add gap.pos
  have d := (c.add (stop 0 size)).add first.pos
  have e := (d.add (stop 2 size)).add last.pos
  refine ⟨size,(e.add (stop 1 size)).add lead.pos,?_⟩
  intro i t
  fin_cases i <;> cases t
  · exact a
  · exact c
  · exact b
  · exact e
  · exact lead.pos
  exact d

namespace Sizes
variable {P : U → Dimensions} (h : Sizes k x P)
include h

theorem patchWidth (d : Fin 3) : Signed k x (fun u => w d (P u).k) :=
  (Rows.horizontal d h.guard).add (.const _ _ 10)

theorem sweep : Signed k x (fun u => (Three.sweep (P u).window).path.len) := by
  have r := h.radius.sub (.const _ _ 1)
  have b := h.middle.add h.east
  have l := h.middle.sub h.west
  have a := h.height.mul ((b.sub l).add (.const _ _ 1))
  have waste := (((r.sub b).sub (.const _ _ 1)).add
    ((r.add h.height).add (.const _ _ 1))).add (Rows.horizontal 1 h.guard)
  have c := ((Signed.const k x 3).mul (r.pow 2)).add ((Signed.const k x 3).mul r)
  apply ((((c.add (.const _ _ 1)).sub a).sub waste).sub (.const _ _ 1)).congr
  intro u
  exact sub_eq_iff_eq_add.mpr (Three.sweep (P u).window).length.symm

-- Identify the windows before applying the sweep and taking its length.
theorem timedSweep (s : U → ℕ) :
    Signed k x (fun u => (Three.sweep ((P u).anchors.timing (s u)).W).path.len) := by
  apply h.sweep.congr
  intro u
  exact congrArg (fun W : (P u).frameScale.Window => (Three.sweep W).path.len)
    (show (P u).window = ((P u).anchors.timing (s u)).W from rfl)

theorem schedule {s : U → ℕ} (insert : Count k x s)
    (east : Signed k x (fun u => (P u).anchors.total true))
    (west : Signed k x (fun u => (P u).anchors.total false)) :
    Rows.Times k x (fun u => (P u).anchors.schedule (s u)) := by
  have back := h.hub.sub (.const _ _ 1)
  have twice := (Signed.const _ _ 2).mul h.radius
  apply Rows.schedule (G := fun u => ((P u).anchors.timing (s u)).gap) h.guard
  · exact h.hub.add h.clearance
  · exact h.middle.sub (Rows.horizontal 2 h.guard)
  · exact ((((Signed.const _ _ 10).add h.hub).add
      ((h.radius.sub (h.middle.add (h.patchWidth 0))).add east)).add twice).add back
  · exact (h.hub.add (((h.timedSweep s).add (.const _ _ 1)).add (Signed.nat insert))).add h.hub
  · exact ((back.add ((h.middle.sub (h.patchWidth 2)).add west)).add back).add (.const _ _ 10)
  exact (((back.add twice).add (h.radius.sub (h.patchWidth 1))).add h.hub).add (.const _ _ 10)

end Sizes
end TriAPX.Program
