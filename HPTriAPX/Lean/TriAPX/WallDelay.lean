module
public import TriAPX.BookTime

/-! Compute the two full synchronized delays and arbitrary prefix
delays. The remaining input to the patch schedule is the insert length. -/
@[expose] public section
namespace TriAPX.Program
open CubicHP.Machine CubicHP.Machine.Stack Patch Slots

namespace Sizes
variable {U R : Type} {k : U → R} {x : U → Tape} {P : U → Dimensions} (h : Sizes k x P)
include h

theorem stem (f : Bool) : Count k x (fun u => (P u).stem f) := by
  have b := h.lanes.div (.const _ _ 2) (fun _ => by decide)
  cases f
  · exact (Count.const _ _ 0).add b
  exact h.columns.add b.succ

theorem marks (f : Bool) : Count k x (fun u => (P u).count f) :=
  (h.stem f).add h.turn

variable {i : U → ℕ}

theorem tag (f : Bool) (j : Count k x i) :
    Count k x (fun u => markLabel (P u).count f (i u)) :=
  labelTime (h.marks f) j (alphabet f)

theorem stripWidth (f : Bool) (j : Count k x i) :
    Signed k x (fun u => (P u).stripWidth f (i u)) :=
  ((Signed.const _ _ 2).mul (Signed.nat (h.tag f j))).add (.const _ _ 4)

theorem delay (f : Bool) (j : Count k x i) :
    Signed k x (fun u => (P u).anchors.delay f (i u)) :=
  Signed.prefix j (fun u => (P u).stripWidth f)
    (fun _ _ _ _ src idx => (h.pull src).stripWidth f idx)

theorem total (f : Bool) : Signed k x (fun u => (P u).anchors.total f) :=
  h.delay f (h.marks f)

theorem rowsAt {s : U → ℕ} (insert : Count k x s) :
    Rows.Times k x (fun u => (P u).anchors.schedule (s u)) :=
  h.schedule insert (h.total true) (h.total false)

end Sizes

theorem patch {U R : Type} {k : U → R} {x : U → Tape} {A : U → Single}
    (h : Sizes k x (fun u => (A u).P))
    (finish : Signed k x (fun u => (A u).rail.finish)) :
    Scan k x (fun u => (A u).rail.J.M.table) :=
  (h.rowsAt finish.pos).scan

end TriAPX.Program
