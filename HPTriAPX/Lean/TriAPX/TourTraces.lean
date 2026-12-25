module
public import TriAPX.TourScene

/-! Pairing each upper wall marker with its lower copy on the
assembled path. Both copies use the same lattice translation. -/
@[expose] public section
namespace TriAPX.Patch
open Finset Slots

namespace Anchors.Insert
variable {k : ℕ} {S : GuardScale k} {A : Anchors S} (I : A.Insert)

theorem margin (b : A.Key) (f : Bool) :
    1 ≤ I.text.pos (b,f) ∧ I.text.pos (b,f)+4*I.text.tag (b,f)+7 ≤ I.text.s := by
  have g := times (A.schedule I.data.s)
  have m := (A.schedule I.data.s).room 0 true
  cases f
  · change 1 ≤ I.inner b ∧ I.inner b+4*A.tag b+7 ≤ (A.schedule I.data.s).s
    have h := I.middle b
    unfold M edge at h
    omega
  change 1 ≤ A.start I.data.s b ∧
    A.start I.data.s b+4*A.tag b+7 ≤ (A.schedule I.data.s).s
  rcases b with ⟨u,i⟩
  cases u
  · have h := A.left_edge I.data.s i
    unfold last at h
    omega
  have h := A.right_edge I.data.s i
  unfold last at h
  omega

def Disks.draw {D : DiskLabels} {C : D.Catalog} {I : A.Insert} (U : I.Disks C)
    (R : Route) (T : I.text.Traces R univ) (Z : C.Placement) (L : Finset C.Id)
    (h : ∀ x, x ∉ L → ∀ s : ℤ, 0 ≤ s → s ≤ (C.text x).s →
      R.Shows ((U.start x : ℤ)+s) ((Z.path x (U.layout.rev x)).atTime s)) :
    U.layout.Drawing where
  path := R
  outer := T
  disks := Z
  released := L
  fits x g s l r := (h x g s l r).2.2

end Anchors.Insert

namespace Single
variable (A : Single) (a : Assignment A.v)

def center : A.P.centerLeg A.rail.J.M :=
  ⟨A.middlePath a,(A.middleEnds a).1,(A.middleEnds a).2,A.middleClock a,
    fun m => A.middleSites a m⟩

def tour := A.P.fill A.rail.J.data.s (A.center a)

def tourScene : A.rail.J.M.Scene (A.tour a).all.path :=
  A.P.scene A.rail.J.data.s (A.center a)

theorem tourMark (b : A.P.anchors.Key) (f : Bool) {s : ℤ} (l : 0 ≤ s)
    (r : s ≤ Strip.steps (A.P.anchors.tag b)) :
    (A.tour a).all.path.Shows ((A.rail.J.text.pos (b,f) : ℤ)-1+s)
      (A.P.markerSite b f s) := by
  cases f
  · exact (A.tour a).readCore (A.middleMark a b l r)
  exact A.P.filledUpper A.rail.J.data.s (A.center a) b l r

def tourTraces : A.rail.J.text.Traces (A.tour a).all.path univ where
  length := (A.tour a).length.symm
  place b z := z+A.P.markerOrigin b
  unique _ _ := fun _ _ h => add_right_cancel h
  step _ _ _ _ h := by rw [Adj,add_sub_add_right_eq_sub]; exact h
  rev b _ := b.1
  first b _ f := (A.rail.J.margin b f).1
  last b _ f := (A.rail.J.margin b f).2
  trace b _ f _ l r := (A.tourMark a b f l r).2.2

theorem tourDisk (x : A.C.Id) (ok : x ∉ A.released a) {s : ℤ}
    (l : 0 ≤ s) (r : s ≤ (A.C.text x).s) :
    (A.tour a).all.path.Shows ((A.U.start x : ℤ)+s)
      (((A.framePose a).path x (A.U.layout.rev x)).atTime s) :=
  (A.tour a).readCore (A.middleDisk a x ok l r)

def tourDrawing : A.U.layout.Drawing :=
  A.U.draw (A.tour a).all.path (A.tourTraces a) (A.framePose a) (A.released a)
    (fun x h s l r => A.tourDisk a x h (s := s) l r)

end Single
end TriAPX.Patch
