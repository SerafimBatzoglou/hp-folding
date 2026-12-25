module
public import TriAPX.SpineTime

/-! Use known visit order to query the literal triples. The inverse
of the numbering locates the tag and the correct side of a strip. -/
@[expose] public section
namespace TriAPX.Program
open CubicHP.Machine CubicHP.Machine.Stack CubicHP.Amplify Slots

def visitOrder (n : ℕ) : Numbering (PairId n) :=
  ⟨8*n,⟨Slots.index,owner,owner_index,index_owner⟩⟩

namespace RackData
variable {U R : Type} {k : U → R} {x : U → Tape} {n i : U → ℕ} {T : U → ℤ}
  {A : ∀ u, Outer (n u) (T u)} (h : RackData k x A)
include h

variable {l r : U → ℤ}

theorem lead (a : Signed k x l) (p : ∀ u, 0 ≤ l u) :
    Signed k x (fun u => ((A u).incoming (p u)).path.len) :=
  ((a.add ((Signed.const _ _ 27).mul h.span)).add
    (Visit.axisAt h.pitch (.const _ _ 0))).congr fun u =>
      ((A u).lead_length (p u) (p u)).1.symm

theorem extent (a : Signed k x l) (c : Signed k x r) (p : ∀ u, 0 ≤ l u) (q : ∀ u, 0 ≤ r u) :
    Signed k x (fun u => ((A u).draw (p u) (q u)).len) := by
  have endpt := Visit.axisAt h.pitch ((Count.const _ _ 16).mul h.size).pred
  have m := (Signed.const _ _ 27).mul h.span
  exact ((((a.add m).add (Visit.axisAt h.pitch (.const _ _ 0))).add h.core).add
    ((m.sub endpt).add c)).congr fun u => ((A u).draw_length (p u) (q u)).symm

theorem text (a : Signed k x l) (c : Signed k x r) (p : ∀ u, 0 ≤ l u) (q : ∀ u, 0 ≤ r u) :
    Scan k x (fun u => (A u).text (p u) (q u)) := by
  refine Scan.indexed (fun u => visitOrder (n u)) (h.extent a c p q).pos
    ((Count.const _ _ 8).mul h.size) ?_
  intro W f z j src idx
  have t := (h.pull src).socket idx (fun w => (Slots.index (j w)).isLt)
  have m := (Visit.stripAt (Pins.count_from h.size src) idx).congr
    (fun w => ((A (f w)).rack.index_data (j w)).2.2.2)
  exact ⟨(((h.lead a p).pull src).add t).pos.succ,
    h.label W f z (fun w => (j w).1) src m⟩

theorem frame : Scan k x (fun u => (A u).frameText) :=
  h.text h.height (h.height.add ((Signed.const _ _ 25).mul h.span)) _ _

theorem slide : Scan k x (fun u => (A u).slideText) :=
  h.text ((Signed.const _ _ 2).mul h.height) ((Signed.const _ _ 2).mul h.height) _ _

end RackData
end TriAPX.Program
