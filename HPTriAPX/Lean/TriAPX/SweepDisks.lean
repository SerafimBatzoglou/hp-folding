module
public import TriAPX.SweepReading

/-! Reorient every retained disk and place it in coordinates of the
third frame. Check both the natural subtraction and the direction bit. -/
@[expose] public section
namespace TriAPX
namespace DiskLabels.Catalog.Placement
variable {D : DiskLabels} {C : D.Catalog} (Z : Placement C) (v : Site)

def translated : Placement C := { Z with origin := fun x => Z.origin x + v }

theorem moveShift (x : C.Id) (z : Site) :
    (Z.translated v).move x z = Z.move x z + v := by
  cases e : Z.up x <;> simp [translated,move,e,add_sub_right_comm,add_assoc]

theorem translateAt (x : C.Id) (b : Bool) (s : ℤ) :
    ((Z.translated v).path x b).atTime s = (Z.path x b).atTime s + v :=
  Z.moveShift v x (((Z.unit x).slide.facing b).atTime s)

theorem flipAt (x : C.Id) (b : Bool) (s : ℤ) :
    (Z.path x b).atTime ((C.text x).s-s) = (Z.path x (!b)).atTime s := by
  rw [← Z.length x b]
  cases b <;> simp [path,Route.placed,Route.facing,Route.reverse]

end DiskLabels.Catalog.Placement

namespace Patch.Anchors.Insert.Disks
open Slots
variable {k : ℕ} {S : GuardScale k} {A : Anchors S} {I : A.Insert}
  {D : DiskLabels} {C : D.Catalog} (U : I.Disks C)

theorem mirrorTime (x : C.Id) (s t : ℤ) :
    (I.T.offset : ℤ)+I.data.s-((U.first x : ℤ)+((C.text x).s-s))-t =
      (U.start x : ℤ)+s-t := by
  have := U.fits x
  unfold start
  omega

end Patch.Anchors.Insert.Disks

namespace Patch.Single
variable (A : Single) (a : Assignment A.v)

def framePose := (A.pose a).translated A.P.midpoint

theorem sweptDisk (x : A.C.Id) (ok : x ∉ A.released a) {s : ℤ}
    (l : 0 ≤ s) (r : s ≤ (A.C.text x).s) :
    (A.sweptPath a).Shows ((A.U.start x : ℤ)+s-A.sweepStart)
      (((A.framePose a).path x (A.U.layout.rev x)).atTime s) := by
  have p := A.sweptRead a (A.insertRetained a x ok (s := (A.C.text x).s-s)
    (by omega) (by omega))
  rw [A.U.mirrorTime,(A.pose a).flipAt,← (A.pose a).translateAt] at p
  exact p

end Patch.Single
end TriAPX
