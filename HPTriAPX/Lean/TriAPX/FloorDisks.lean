module
public import TriAPX.FloorHost

/-! Locate every catalog interval relative to the end of the reflected
insert, using the same absolute origin as the floor copies. -/
@[expose] public section
namespace TriAPX.Patch
open Slots
variable {k : ℕ} {S : GuardScale k} {D : DiskLabels} {C : D.Catalog}

namespace Schedule.Space
variable {α : Type} [Fintype α] {M : Schedule k}
    {L : DiskLabels.Layout C α} (H : M.Space L) (S : GuardScale k)

theorem slit : ((H.roof S).unit 2).slit = (H.anchorCopy S).lo.val + M.ar := by
  rw [H.aligned]
  exact (H.placed S).three.extent.2.2.trans ((H.placed S).times 0 true).1

theorem interval (x : C.Id) :
    ((H.full S).series.item x.1 x.2).lo.val = (H.anchorCopy S).lo.val + L.start x ∧
    ((H.full S).series.item x.1 x.2).hi.val = (H.anchorCopy S).lo.val + L.start x + (C.text x).s := by
  rw [H.aligned,H.offset]
  change (H.full S).host.spelling.pad + (S.span + L.start x) =
    (H.full S).host.spelling.pad + S.span + L.start x ∧
    (H.full S).host.spelling.pad + (S.span + L.start x) + (C.text x).s =
      (H.full S).host.spelling.pad + S.span + L.start x + (C.text x).s
  simp only [Nat.add_assoc,and_self]

end Schedule.Space

namespace Anchors.Insert.Disks
variable {A : Anchors S} {I : A.Insert} (U : I.Disks C)

abbrev allDisks := U.valid.space.full S
def item (x : C.Id) := U.allDisks.series.item x.1 x.2

theorem beforeSlit : ((U.valid.roof.unit 2).slit : ℤ) = (U.anchors.zero : ℤ) + S.K := by
  have h : (U.valid.roof.unit 2).slit = U.anchors.J.lo.val + I.M.ar := U.valid.space.slit S
  have g : (I.M.ar : ℤ) = (I.T.offset : ℤ) + I.data.s + S.K := I.T.remaining
  unfold Located.zero
  omega

theorem clock (x : C.Id) :
    (U.item x).lo.val + (U.first x+(C.text x).s) = U.anchors.zero ∧
    (U.item x).hi.val + U.first x = U.anchors.zero := by
  have t : (U.item x).lo.val = U.anchors.J.lo.val + U.start x ∧
    (U.item x).hi.val = U.anchors.J.lo.val + U.start x + (C.text x).s :=
    U.valid.space.interval S x
  have := U.fits x
  unfold start at t
  unfold Located.zero
  omega

theorem inZone {n : ℕ} {M T q : ℤ} (R : I.Run n M T q) {x : C.Id}
    (early : U.first x + (C.text x).s ≤ R.cut) :
    (R.floor U.anchors).start ≤ (U.item x).lo.val ∧
      (U.item x).hi.val < (U.valid.roof.unit 2).slit := by
  change U.anchors.zero - R.cut ≤ _ ∧ _
  have := U.clock x
  have := U.beforeSlit
  have := S.ample
  omega

end Anchors.Insert.Disks
end TriAPX.Patch
