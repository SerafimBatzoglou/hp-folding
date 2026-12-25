module
public import TriAPX.EastRoof

/-! The full X connector joins the first A and B visits. -/
@[expose] public section
namespace TriAPX.Patch.Dimensions
variable (P : Dimensions) (n : ℕ)

def eastTrip : EastRoof (P.R/2+w 0 P.k) P.R P.K (P.fullWall true).path.len where
  left := by
    have := P.frameRoom 0
    have := P.frame
    rw [w]
    omega
  right := by have := P.frameRoom 0; omega
  high := P.frame.1
  wall := ⟨(P.fullWall true).path,P.eastWall.1,P.eastWall.2,rfl,fun m => P.eastSites m⟩

def outwardWall := P.eastTrip.all.path

theorem outwardEnds :
    P.outwardWall.start = (P.R/2+c 0 P.k,P.R+P.K) ∧
    P.outwardWall.finish = (0,-(P.R-1)-P.K) := by
  rw [outwardWall,P.eastTrip.all.start,P.eastTrip.all.finish,w]
  simp only [Prod.mk.injEq]; exact ⟨⟨by ring,trivial⟩,trivial⟩

theorem outwardSites {z : Site} (m : P.outwardWall.visits z) :
    (P.R/2+c 0 P.k ≤ z.1 ∧ z.1 ≤ P.R ∧ P.R ≤ z.2 ∧ z.2 ≤ P.R+P.K ∧
      (z.1 < P.R/2+w 0 P.k → z.2 = P.R+P.K)) ∨
    (z.1 = P.R ∧ 0 ≤ z.2 ∧ z.2 ≤ P.R) ∨
    (0 ≤ z.1 ∧ z.1 ≤ P.R ∧ z.2 = z.1-P.R) ∨
    (z.1 = 0 ∧ -(P.R-1)-P.K ≤ z.2 ∧ z.2 ≤ -P.R) := by
  have g := P.eastTrip.bounds m
  rw [show P.R/2+w 0 P.k-10 = P.R/2+c 0 P.k by rw [w]; ring] at g
  exact g

def outwardStart := ((P.anchors.schedule n).finish 0 false : ℤ)

theorem outwardClock :
    P.outwardStart n+P.outwardWall.len = (P.anchors.schedule n).b := by
  have g := P.eastClock n
  simp only [wallClock,ite_true] at g
  rw [outwardStart,outwardWall,P.eastTrip.size]
  omega

theorem outwardGap {k : ℕ} (M : Schedule k) :
    M.X = (M.b : ℤ)-(M.finish 0 false : ℤ) := rfl

theorem outwardLen : P.outwardWall.len = (P.anchors.schedule n).X := by
  rw [outwardGap]
  exact eq_sub_of_add_eq' (P.outwardClock n)

theorem outwardRead (i : Fin (P.count true)) {s : ℤ} (l : 0 ≤ s)
    (r : s ≤ Strip.steps (markLabel P.count true i)) :
    let b : P.anchors.Key := ⟨true,i⟩
    P.outwardWall.Shows ((P.anchors.start n b : ℤ)-1+s-P.outwardStart n)
      (P.markerSite b true s) := by
  let b : P.anchors.Key := ⟨true,i⟩
  have m := P.eastTrip.read (P.wallRead n b l r)
  have u (x : ℤ) : 10+P.K + (x-P.wallClock true n) = x-P.outwardStart n := by
    simp only [wallClock,outwardStart,ite_true]
    ring
  have e : b.1 = true := rfl
  rw [e,u] at m
  exact m

end TriAPX.Patch.Dimensions
