module
public import TriAPX.WallLinks

/-! Read the full wall paths at the positions prescribed for the
upper visits. Their clocks account for the vertical guard leads. -/
@[expose] public section
namespace TriAPX.Patch.Dimensions
variable (P : Dimensions) (f : Bool) (n : ℕ)

def wallClock := if f then ((P.anchors.schedule n).finish 0 false : ℤ)+(10+P.K)
  else ((P.anchors.schedule n).finish 0 true : ℤ)+(P.K-1)

theorem wallEntry :
    P.roofStart f n = P.wallClock f n + (P.wallFirst f-10-P.wallLo f) := by
  have m : P.anchors.W.m = P.R/2 := rfl
  have k : P.frameScale.K = P.K := rfl
  have x : P.anchors.x f 0 = P.R/2+P.relative f 0 := rfl
  have d : P.anchors.delay f 0 = 0 := by simp [Anchors.delay]
  rw [roofStart,Anchors.time,m,x,k,d,P.firstRef]
  cases f <;> simp only [wallClock,wallLo,orderX,ite_true,Bool.false_eq_true,ite_false] <;> ring

theorem wallRead (b : P.anchors.Key) {s : ℤ} (l : 0 ≤ s) (r : s ≤ Strip.steps (P.anchors.tag b)) :
    (P.fullWall b.1).path.Shows
      ((P.anchors.start n b : ℤ)-1+s-P.wallClock b.1 n) (P.markerSite b true s) := by
  have v := P.wallMark b n l r
  have u := (P.markedWall b.1).extendAt (P.wallRoom b.1).1.le (P.wallRoom b.1).2.le v
  rw [P.wallEntry,show ∀ x y z : ℤ, x+(y-(z+x)) = y-z by intros; ring] at u
  exact u

theorem eastClock :
    P.wallClock true n+(P.fullWall true).path.len+2*P.R+(P.K-1) =
      (P.anchors.schedule n).b := by
  have e : ((P.anchors.schedule n).b : ℤ)-(P.anchors.schedule n).finish 0 false =
      10+P.K + (P.R-(P.R/2+w 0 P.k)+P.anchors.total true) + 2*P.R + (P.K-1) :=
    P.anchors.outward n
  rw [P.fullWallLen]
  simp only [wallClock,wallLo,wallHi,ite_true]
  omega

theorem westClock :
    P.wallClock false n+(P.fullWall false).path.len+(P.K-1)+10 =
      (P.anchors.schedule n).pr := by
  have e : ((P.anchors.schedule n).pr : ℤ)-(P.anchors.schedule n).finish 0 true =
      (P.K-1) + (P.R/2-w 2 P.k+P.anchors.total false) + (P.K-1) + 10 :=
    P.anchors.returning n
  rw [P.fullWallLen]
  simp only [wallClock,wallLo,wallHi,Bool.false_eq_true,ite_false]
  omega

end TriAPX.Patch.Dimensions
