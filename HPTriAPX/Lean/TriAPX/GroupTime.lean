module
public import TriAPX.WallTime

/-! Timing the final repeated groups and the floor between them.
Shifts are in units of the tolerance, delays in units of strip width. -/
@[expose] public section
namespace TriAPX.Program
open CubicHP.Machine CubicHP.Machine.Stack Patch Slots

namespace Sizes
variable {U R : Type} {k : U → R} {x : U → Tape} {P : U → Dimensions} (h : Sizes k x P)
include h
variable {i : U → ℕ}

theorem groupFirst (f : Bool) : Count k x (fun u => (P u).turns.first f) :=
  (h.marks f).sub h.turn

theorem groupShift (f : Bool) (a : Count k x i) :
    Signed k x (fun u => (P u).turns.shift f (i u)) :=
  h.delta (a.sub (h.groupFirst f))

theorem groupExtra (f : Bool) (a : Count k x i) :
    Signed k x (fun u => (P u).turns.extra f (i u)) :=
  (h.delay f a).sub (h.delay f (h.groupFirst f))

theorem groupArrival (f : Bool) (a : Count k x i) :
    Signed k x (fun u => (P u).turns.arrival f (i u)) :=
  (h.groupShift f a).add (h.groupExtra f a)

theorem groupSpan (f : Bool) : Signed k x (fun u => (P u).turns.span f) :=
  (h.groupShift f (h.marks f).pred).add (h.stripWidth f (h.marks f).pred)

theorem duration (f : Bool) : Signed k x (fun u => (P u).turns.duration f) :=
  (h.groupSpan f).add (h.groupExtra f (h.marks f))

theorem groupX (f : Bool) : Signed k x (fun u => (P u).turns.x f) :=
  h.socketX f (h.groupFirst f)

theorem floorSteps :
    Signed k x (fun u => (P u).turns.floorSteps (P u).M (P u).T (P u).q) := by
  have l := ((h.groupX false).sub (h.groupSpan false)).sub (.const _ _ 10)
  have r := (h.groupX true).sub (.const _ _ 10)
  have a := (r.sub l).add ((Signed.const _ _ 2).mul h.large)
  exact (a.add (((Signed.const _ _ 21).add (Signed.nat h.lanes)).mul h.pitch)).sub (.const _ _ 1)

theorem cross :
    Signed k x (fun u => (P u).turns.cross (P u).M (P u).T (P u).q) :=
  (((h.duration false).add (.const _ _ 10)).add h.floorSteps).add (.const _ _ 10)

theorem offset {s : U → ℕ} (d : Count k x s) :
    Count k x (fun u => ((P u).anchors.timing (s u)).offset) :=
  ((((h.rowsAt d).finish 1 false).add h.hub.pos).add (h.timedSweep s).pos).succ

theorem anchorTime {s : U → ℕ} (d : Count k x s) (f : Bool) (a : Count k x i) :
    Signed k x (fun u => (P u).anchors.time (s u) f (i u)) := by
  have test : Check k x (fun _ => f = true) := ⟨fun _ => f,Fast.const _ _ _,fun _ => Iff.rfl⟩
  have c := h.rowsAt d
  have x₀ := h.socketX f a
  have p := ((Signed.nat (c.finish 0 false)).add ((Signed.const _ _ 10).add h.hub)).add
    (x₀.sub (h.middle.add (h.patchWidth 0)))
  have q := ((Signed.nat (c.finish 0 true)).add (h.hub.sub (.const _ _ 1))).add (h.middle.sub x₀)
  exact (test.branch p q).add (h.delay f a)

end Sizes
end TriAPX.Program
