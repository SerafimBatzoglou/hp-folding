module
public import TriAPX.TourCrown

/-! The full HP word and its realized score, including both ordinary
sectors, both bridges and both polar tails. -/
@[expose] public section
namespace TriAPX

namespace DiskLabels.Layout.Drawing
variable {D : DiskLabels} {C : Catalog D} {α : Type} [Fintype α]
  {L : Layout C α} (A : L.Drawing)

def shifted (v : Site) : L.Drawing where
  path := A.path.shift v
  outer := A.outer.placed (· + v) (fun _ _ h => add_right_cancel h)
    (by intro x y h; rw [Adj,add_sub_add_right_eq_sub]; exact h)
  disks := A.disks.translated v
  released := A.released
  fits x h s l r := by
    rw [A.disks.translateAt]
    exact congrArg (· + v) (A.fits x h s l r)

end DiskLabels.Layout.Drawing

namespace Patch.Schedule.Space
open Slots
variable {k : ℕ} {M : Schedule k} {D : DiskLabels} {C : D.Catalog}
  {α : Type} [Fintype α] [DecidableEq α] {L : DiskLabels.Layout C α}
  (H : M.Space L) (S : GuardScale k) {O : Outline} (T : Tour O M)
  (kEq : S.core.K = O.k) (eEq : S.core.e = O.e)

def realize : Fold (H.full S).host.word :=
  (S.free (T.crown S.core kEq eEq)).fold (H.full S).host

theorem cost (A : L.Drawing) (V : M.Scene A.path) (e : T.all.path = A.path) :
    ceiling (H.full S).host.word ≤
      (H.realize S T kEq eEq).score+releaseRate D.bound*A.released.card :=
  H.loss (A.shifted O.dropBy) (V.shift O.dropBy) S (T.crown S.core kEq eEq)
    (congrArg (fun r : Route => r.shift O.dropBy) e)

end Patch.Schedule.Space

namespace Patch.Anchors.Insert.Disks
open Slots Finset
variable {k : ℕ} {S : GuardScale k} {A : Anchors S} {I : A.Insert}
  {D : DiskLabels} {C : D.Catalog} (U : I.Disks C)
  {O : Outline} (T : Tour O I.M) (kEq : S.core.K = O.k) (eEq : S.core.e = O.e)

theorem drawCost (V : I.M.Scene T.all.path) (B : I.text.Traces T.all.path univ)
    (Z : C.Placement) (L : Finset C.Id)
    (h : ∀ x, x ∉ L → ∀ s : ℤ, 0 ≤ s → s ≤ (C.text x).s →
      T.all.path.Shows ((U.start x : ℤ)+s) ((Z.path x (U.layout.rev x)).atTime s)) :
    ceiling U.valid.host.word ≤
      (U.valid.space.realize S T kEq eEq).score+releaseRate D.bound*L.card :=
  U.valid.space.cost S T kEq eEq (U.draw T.all.path B Z L h) V rfl

end Patch.Anchors.Insert.Disks

namespace Patch.Single
variable (A : Single) (a : Assignment A.v)

def realize : Fold A.word :=
  A.U.valid.space.realize A.P.frameScale (A.tour a) rfl rfl

theorem releasedCost : ceiling A.word ≤
    (A.realize a).score+releaseRate A.D.bound*(A.released a).card :=
  A.U.drawCost (A.tour a) rfl rfl (A.tourScene a) (A.tourTraces a)
    (A.framePose a) (A.released a) (fun x h s l r => A.tourDisk a x h (s := s) l r)

theorem cost : ceiling A.word ≤
    (A.realize a).score+releaseRate A.D.bound*(failures A.F a).card := by
  rw [←A.releaseCount]
  exact A.releasedCost a

end Patch.Single
end TriAPX
