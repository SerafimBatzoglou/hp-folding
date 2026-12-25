module
public import TriAPX.DiskRuns

/-! Each test occupies the central twentieth of its cell on either
side. The only sites on its baseline are the two ports. -/
@[expose] public section
namespace TriAPX.Patch

theorem Dimensions.tiny (P : Dimensions) :
    3*P.D.K ≤ P.m ∧ 40*P.m < P.step ∧ 3*P.D.K < P.T ∧ 0 < P.m := by
  have := P.scaleSeparation
  have := P.sizes
  have := P.localMin
  have := P.grid
  have := P.D.scales
  have := P.spacing
  have := P.buffer
  have := le_mul_of_one_le_left (show 0 ≤ P.m by omega)
    (show 1 ≤ (P.q : ℤ)+1 by omega)
  omega

namespace Single
open Formula Dimensions
variable (A : Single) (a : Assignment A.v)

def thick (u : Request A.n) := if A.F.skip a u then A.P.layer else 3*A.P.m

theorem testBox (u : Request A.n) {z : Site} (h : (A.testRun a u).visits z) :
    20*|z.1-A.cellAt a u*A.P.step| < A.P.step ∧
    A.altitude a u ≤ z.2 ∧ z.2 ≤ A.altitude a u + A.thick a u ∧
    (z.2 = A.altitude a u → z = (A.testRun a u).start ∨ z = (A.testRun a u).finish) := by
  rw [(A.testSame a u).1,(A.testSame a u).2.1]
  have p := A.testPose a u
  unfold testRun at h
  unfold thick
  split_ifs at h ⊢
  · have k := A.P.releaseFits (A.pose a) (A.testDisk u) (A.smallTest u) true h
    have y := ((A.pose a).replace_sites (A.testDisk u) A.P.layerFit.1
      (A.P.layerFit.2.1.trans_eq (A.smallTest u).symm) A.P.layerFit.2.2.1 true h).2.1
    rw [p.1] at k
    rw [p.2.1,p.1,ite_eq_left rfl] at y
    exact ⟨k.1,y.1,y.2,k.2.2⟩
  have q := box (P := A.P) (A.pose a) (A.testDisk u) true h
  rw [p.2.1,p.1,A.smallTest,ite_eq_left rfl] at q
  have t := A.P.tiny
  change |z.1-A.cellAt a u*A.P.step| ≤ 2*A.P.m ∧
    (A.altitude a u ≤ z.2 ∧ z.2 ≤ A.altitude a u+3*A.P.D.K+2*A.P.m) ∧ _ at q
  exact ⟨by omega,q.2.1.1,by omega,q.2.2⟩

end Single
end TriAPX.Patch
