module
public import TriAPX.RunTime

/-! Exact starts on main and short rows from the formula and the
catalog. The reversal used for the test number is selected by parity. -/
@[expose] public section
namespace TriAPX.Program
open CubicHP.Machine CubicHP.Machine.Stack CubicHP.Amplify Patch Finset Formula

structure Drawing {U R : Type} (k : U → R) (x : U → Tape) (A : U → Single) : Prop where
  inventory : Inventory k x A
  data : Ready k x (fun u => (A u).F)

namespace Drawing
variable {U V R : Type} {k : U → R} {x : U → Tape} {A : U → Single}
  (h : Drawing k x A)
include h

theorem pull {f : V → U} {z : V → Tape}
    (src : Fast (fun w => k (f w)) z (fun w => x (f w))) :
    Drawing (fun w => k (f w)) z (fun w => A (f w)) :=
  ⟨h.inventory.pull src,h.data.pull src⟩

variable (i : ∀ u, Fin (A u).n) (a : Count k x (fun u => (i u).val))
include a

theorem lane (t : Option Advance) :
    LaneTime k x (fun u => (A u).part.row (i u,t)) :=
  ⟨h.inventory.sizes,(((Count.const _ _ 0).add
    ((Count.const _ _ 47).mul a)).add (.const _ _ (within t))).succ,
    .const _ _ (if t.isSome then 0 else 4)⟩

theorem block : Count k x (fun u => 95*((A u).n-1-(i u).val)) :=
  (Count.const _ _ 95).mul (h.data.len.pred.sub a)

theorem main : RunTime k x (fun u => (A u).book.longRow (i u)) := by
  refine ⟨h.inventory,h.lane i a none,.const _ _ 49,?_⟩
  intro W f z j src idx
  have t := Pins.count_from (h.block i a) src
  exact (t.add ((Count.const _ _ 46).add idx)).congr
    fun w => ((A (f w)).testSlot (i (f w)) (j w)).symm

theorem brief (t : Advance) : RunTime k x (fun u => (A u).book.shortRow (i u) t) := by
  refine ⟨h.inventory,h.lane i a (some t),.const _ _ 1,?_⟩
  intro W f z j src _
  have e := Pins.count_from (h.block i a) src
  exact (e.add (.const _ _ (45-(23*t.1.val+t.2.val)))).congr
    fun w => (checkSlot (A (f w)) (i (f w)) t (j w)).symm

theorem mainStart (j : Fin 49) :
    Signed k x (fun u => ((A u).book.longRow (i u)).start (A u).rail j) := by
  have b := h.main i a
  apply b.start (fun _ => j) (.const _ _ j.val)
  exact Signed.pick (Selects.bit b.lane.direction)
    (fun u d => (A u).book.cell (i u) ((testNumber d).symm j))
    (fun d => testCell (A := A) (i := i) h.data a ((testNumber d).symm j))

theorem briefStart (t : Advance) :
    Signed k x (fun u => ((A u).book.shortRow (i u) t).start (A u).rail (0 : Fin 1)) :=
  (h.brief i a t).start (fun _ => (0 : Fin 1)) (.const _ _ 0)
    (briefCell (A := A) (i := i) h.data a t)

end Drawing
end TriAPX.Program
