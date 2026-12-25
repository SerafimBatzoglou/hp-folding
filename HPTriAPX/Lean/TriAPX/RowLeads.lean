module
public import TriAPX.RowEnds

/-! The ten-step approaches at both ends, including travel through
the adjacent part of the strip window up to any chosen contact. -/
@[expose] public section
namespace TriAPX.Patch.Dimensions.Lane
open RowClock
variable {P : Dimensions} (r : Lane P) (I : P.anchors.Insert)

def time (f : Bool) : ℤ := I.data.pos (r.key f)
def L := orient r.forward
  (if !r.forward then r.time I false+2*r.width false+9 else r.time I false-11)
def R := orient r.forward
  (if r.forward then r.time I true+2*r.width true+9 else r.time I true-11)

private theorem leadIn {p w T t : ℤ} (f : Bool) (a : 4 ≤ w) (b : 2*w+10 ≤ T)
    (h : p+3 ≤ t ∧ t ≤ p+2*w-5) :
    0 < orient f (if !f then p+2*w+9 else p-11) - orient f t ∧
    orient f (if !f then p+2*w+9 else p-11) - orient f t ≤ T :=
  (leads (x := 0) (outer := !f) (f := f) a b h rfl rfl).2

private theorem leadOut {p w T t : ℤ} (f : Bool) (a : 4 ≤ w) (b : 2*w+10 ≤ T)
    (h : p+3 ≤ t ∧ t ≤ p+2*w-5) :
    0 < orient f t - orient f (if f then p+2*w+9 else p-11) ∧
    orient f t - orient f (if f then p+2*w+9 else p-11) ≤ T := by
  have v := leadIn (!f) a b h
  cases f <;> simp only [orient,Bool.not_false,Bool.not_true,ite_true,Bool.false_eq_true,
    ite_false] at * <;> omega

variable {I} {C : P.D.Catalog} (U : I.Disks C)

theorem marker (f : Bool) {j : Idx U.valid.host.word}
    (h : j ∈ block U.valid.host.word ((U.wall f).copy (r.ix f))) :
    r.time I f + 3 ≤ (U.anchors.zero : ℤ)-j.val ∧
    (U.anchors.zero : ℤ)-j.val ≤ r.time I f + 2*r.width f-5 := by
  have v := U.anchors.read (r.range f).2 h
  change r.time I f+3 ≤ _ ∧ _ ≤ r.time I f+4*markLabel P.count f (r.ix f)+3 at v
  unfold width stripWidth
  omega

theorem before {a : Idx U.valid.host.word}
    (h : a ∈ block U.valid.host.word ((U.wall false).copy (r.ix false))) :
    stamp r.forward U.anchors.zero a < r.L I ∧
    r.L I-stamp r.forward U.anchors.zero a ≤ P.T := by
  have t := leadIn r.forward (r.margin false).1 (r.margin false).2 (r.marker U false h)
  exact ⟨sub_pos.mp t.1,t.2⟩

theorem after {b : Idx U.valid.host.word}
    (h : b ∈ block U.valid.host.word ((U.wall true).copy (r.ix true))) :
    r.R I < stamp r.forward U.anchors.zero b ∧
    stamp r.forward U.anchors.zero b-r.R I ≤ P.T := by
  have t := leadOut r.forward (r.margin true).1 (r.margin true).2 (r.marker U true h)
  exact ⟨sub_pos.mp t.1,t.2⟩

end TriAPX.Patch.Dimensions.Lane
