module
public import TriAPX.WestRoof

/-! Realization of Y₁ on the schedule of the generated third frame. -/
@[expose] public section
namespace TriAPX.Patch.Dimensions
variable (P : Dimensions) (n : ℕ)

theorem frameRoom (d : Fin 3) : 0 < c d P.k ∧ w d P.k < P.K ∧ P.K+20 < P.R/2 := by
  have := P.radius.2.2.2.2.2
  have := P.threshold
  have := P.buffer
  exact ⟨(socket d P.frameScale).1,(Timing.wide (S := P.frameScale) d).1,by omega⟩

def leftReturn : WestRoof (P.R/2) P.R (P.R-1+P.K) (c 2 P.k) (P.fullWall false).path.len where
  width := (P.frameRoom 2).2.1.trans (by have := (P.frameRoom 2).2.2; omega)
  height := by have := P.frame; omega
  wall := ⟨(P.fullWall false).path,P.westWall.1,P.westWall.2,rfl,fun m => P.westSites m⟩

def returnWall := P.leftReturn.all.path

theorem returnEnds :
    P.returnWall.start = (P.R/2,P.R-1+P.K) ∧
    P.returnWall.finish = (c 2 P.k,P.R-1+P.K) :=
  ⟨P.leftReturn.all.start,P.leftReturn.all.finish⟩

theorem returnSites {z : Site} (m : P.returnWall.visits z) :
    c 2 P.k ≤ z.1 ∧ z.1 ≤ P.R/2 ∧ P.R ≤ z.2 ∧ z.2 ≤ P.R-1+P.K ∧
      (z.1 = c 2 P.k → z.2 = P.R-1+P.K) := P.leftReturn.bounds m

def returnStart := ((P.anchors.schedule n).finish 0 true : ℤ)

theorem returnClock :
    P.returnStart n+P.returnWall.len = (P.anchors.schedule n).pr := by
  have g := P.westClock n
  simp only [wallClock,Bool.false_eq_true,ite_false] at g
  rw [returnStart,returnWall,P.leftReturn.size]
  omega

theorem returnGap {k : ℕ} (M : Schedule k) :
    M.Y₁ = (M.pr : ℤ)-(M.finish 0 true : ℤ) := rfl

theorem returnLen : P.returnWall.len = (P.anchors.schedule n).Y₁ := by
  rw [returnGap]
  exact eq_sub_of_add_eq' (P.returnClock n)

theorem returnRead (i : Fin (P.count false)) {s : ℤ} (l : 0 ≤ s)
    (r : s ≤ Strip.steps (markLabel P.count false i)) :
    let b : P.anchors.Key := ⟨false,i⟩
    P.returnWall.Shows ((P.anchors.start n b : ℤ)-1+s-P.returnStart n)
      (P.markerSite b true s) := by
  let b : P.anchors.Key := ⟨false,i⟩
  have m := P.leftReturn.read (P.wallRead n b l r)
  have u (x : ℤ) : P.R-1+P.K-P.R + (x-P.wallClock false n) = x-P.returnStart n := by
    simp only [wallClock,returnStart,Bool.false_eq_true,ite_false]
    ring
  have e : b.1 = false := rfl
  rw [e,u] at m
  exact m

end TriAPX.Patch.Dimensions
