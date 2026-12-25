module
public import TriAPX.RowWalk

/-! Complete row paths and their exact clock, first from left to
right and then in near-to-far order. -/
@[expose] public section
namespace TriAPX.Patch

theorem readFacing (X Y : Route) (b : Bool) (l k d : ℤ) (s : X.len = l)
    (w : Y.len = k) (agree : ∀ t : ℤ, 0 ≤ t → t ≤ k → X.atTime (d+t) = Y.atTime t)
    {t : ℤ} (lo : 0 ≤ t) (hi : t ≤ k) :
    (X.facing b).atTime ((if b then l-d-k else d)+t) = (Y.facing b).atTime t := by
  cases b
  · exact agree t lo hi
  change X.atTime (X.len-(l-d-k+t)) = Y.atTime (Y.len-t)
  rw [s,w,show l-(l-d-k+t) = d+(k-t) by ring]
  exact agree _ (by omega) (by omega)

namespace Single.Assigned
open Formula Dimensions
variable {A : Single} {a : Assignment A.v} {B : A.P.Program A.C} (D : A.Assigned a B)

def walk : RowWalk where
  y := A.P.height B.r.i
  l := B.r.left
  r := B.r.right
  low := by
    have := (A.P.rowHeights (B.r.valid.2.trans (Nat.le_succ _))).1
    have := A.P.layerFit
    have := A.P.room
    omega
  space := by
    change B.r.left < B.r.foot
    have := B.r.baseRoom
    have := A.P.room
    have := A.P.distances.2.1
    omega
  body := D.body

theorem walkTime : D.walk.path.len = B.len := D.length

theorem matchTest (i : Fin B.n) (t : ℤ) (lo : 0 ≤ t) (hi : t ≤ B.width i) :
    D.walk.path.atTime (B.offset i+t) = (A.testRun a (D.u i)).atTime t := by
  obtain ⟨l,h,e⟩ := D.atDisk i lo hi
  have q := D.walk.read (x := B.offset i+t) l h
  have p : D.walk.body.path = D.body.path := rfl
  have b : D.walk.depth = depth (A := A) B.r := rfl
  rw [p,b] at q
  exact q.trans e

def run := D.walk.path.facing B.r.forward

theorem runLen : D.run.len = B.len := (Route.readLen ..).trans D.walkTime

theorem runEnds :
    D.run.start = ((if B.r.forward then B.r.right else B.r.left),-1) ∧
    D.run.finish = ((if B.r.forward then B.r.left else B.r.right),-1) := by
  have p : D.walk.path.start = (B.r.left,-1) ∧ D.walk.path.finish = (B.r.right,-1) :=
    D.walk.ends
  cases h : B.r.forward <;> simp [run,Route.facing,h,p,Route.reverse_start,Route.reverse_finish]

theorem readTest (i : Fin B.n) {t : ℤ} (l : 0 ≤ t) (h : t ≤ B.width i) :
    D.run.atTime ((if B.r.forward then B.len-B.offset i-B.width i else B.offset i)+t) =
      (A.diskRun a (B.x i)).atTime t := by
  have w : (A.testRun a (D.u i)).len = B.width i := by
    rw [(A.testSame a (D.u i)).2.2,D.disk]
    rfl
  have f : (A.lane (D.u i)).forward = B.r.forward := by
    unfold Lane.forward
    rw [D.row]
  have x : A.diskRun a (B.x i) = (A.testRun a (D.u i)).facing B.r.forward := by
    rw [←D.disk,A.runTest,f]
  rw [x]
  exact readFacing _ _ _ _ _ _ D.walkTime w (D.matchTest i) l h

theorem timed (i : Fin B.n) {t : ℤ} (l : 0 ≤ t) (h : t ≤ B.width i) :
    D.run.atTime (B.start A.rail i-A.rail.rowBase B.t+t) =
      (A.diskRun a (B.x i)).atTime t := by
  rw [Program.start,add_sub_cancel_left]
  exact D.readTest i l h

end Single.Assigned
end TriAPX.Patch
