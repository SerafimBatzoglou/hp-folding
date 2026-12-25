module
public import TriAPX.CoreTime

/-! An individual test time uses only the total duration, the
nominal cell coordinate and the widths on the appropriate side. -/
@[expose] public section
namespace TriAPX.Program
open CubicHP.Machine CubicHP.Machine.Stack CubicHP.Amplify Patch Finset Formula

structure RunTime {U R : Type} (k : U → R) (x : U → Tape) {A : U → Single}
    (B : ∀ u, (A u).P.Program (A u).C) : Prop where
  inventory : Inventory k x A
  lane : LaneTime k x (fun u => (B u).r)
  count : Count k x (fun u => (B u).n)
  atSlot : ∀ (W : Type) (f : W → U) (z : W → Tape) (j : ∀ w, Fin (B (f w)).n),
    Fast (fun w => k (f w)) z (fun w => x (f w)) →
    Count (fun w => k (f w)) z (fun w => (j w).val) →
    Count (fun w => k (f w)) z (fun w => ((B (f w)).x (j w)).2.val)

namespace RunTime
variable {U V R : Type} {k : U → R} {x : U → Tape} {A : U → Single}
  {B : ∀ u, (A u).P.Program (A u).C} (h : RunTime k x B)
include h

theorem pull {f : V → U} {z : V → Tape}
    (src : Fast (fun w => k (f w)) z (fun w => x (f w))) :
    RunTime (fun w => k (f w)) z (fun w => B (f w)) :=
  ⟨h.inventory.pull src,h.lane.pull src,Pins.count_from h.count src,fun W g y j t =>
    h.atSlot W (f ∘ g) y j (t.trans (src.pull g))⟩

theorem width (i : ∀ u, Fin (B u).n) (a : Count k x (fun u => (i u).val)) :
    Signed k x (fun u => (B u).width (i u)) :=
  h.inventory.span (fun u => (B u).x (i u)) (h.atSlot U id x i (.refl _ _) a)

theorem excess (i : ∀ u, Fin (B u).n) (a : Count k x (fun u => (i u).val)) :
    Signed k x (fun u => Dimensions.Lane.excess (A u).P ((B u).x (i u))) :=
  (h.width i a).sub ((Signed.const _ _ 2).mul h.inventory.sizes.port)

theorem length : Signed k x (fun u => (B u).len) :=
  h.lane.duration.add (Signed.sum h.count
    (fun u j => Dimensions.Lane.excess (A u).P ((B u).x j))
    (fun _ _ _ j src idx => (h.pull src).excess j idx))

theorem past (i : ∀ u, Fin (B u).n) (a : Count k x (fun u => (i u).val)) :
    Signed k x (fun u => (B u).past (i u)) := by
  have t := Signed.sum h.count (fun u j =>
    if (if (B u).r.forward then j < i u else i u < j)
    then Dimensions.Lane.excess (A u).P ((B u).x j) else 0) (by
      intro W f z j src idx
      have d := h.pull src
      have p := Pins.count_from a src
      have e := d.excess j idx
      have r := (Check.lt idx p).branch e (.const _ _ 0)
      have s := (Check.lt p idx).branch e (.const _ _ 0)
      apply (Signed.choose d.lane.direction r s).congr
      intro w
      split <;> simp only [Fin.lt_def])
  exact t.congr fun _ => (sum_filter _ _).symm

theorem start (i : ∀ u, Fin (B u).n) (a : Count k x (fun u => (i u).val))
    (cell : Signed k x (fun u => (B u).j (i u))) :
    Signed k x (fun u => (B u).start (A u).rail (i u)) := by
  have c := (h.lane.cell cell).add (h.past i a)
  exact (h.inventory.rail.rowBase h.lane.index.pred).add
    (Signed.choose h.lane.direction ((h.length.sub c).sub (h.width i a)) c)

end RunTime
end TriAPX.Program
