module
public import TriAPX.PoseBox

/-! Gate and test routes in left-to-right reading. A release has the
same two ports and the same number of lattice steps as the full disk. -/
@[expose] public section
namespace TriAPX.Patch.Single
open Dimensions Formula
variable (A : Single) (a : Assignment A.v)

def supplyRun (i : Fin A.P.N) := (A.pose a).path (A.gate i) false

theorem smallTest (u : Request A.n) : A.C.radius (A.testDisk u).1 (A.testDisk u).2 = A.P.m :=
  A.small u.1 u.2

def testRun (u : Request A.n) :=
  if A.F.skip a u then A.P.release (A.pose a) (A.testDisk u) (A.smallTest u) true
  else (A.pose a).path (A.testDisk u) true

theorem supplyEnds (i : Fin A.P.N) :
    (A.supplyRun a i).start = (A.P.gate i-A.P.port,-A.P.T) ∧
    (A.supplyRun a i).finish = (A.P.gate i+A.P.port,-A.P.T) ∧
    (A.supplyRun a i).len = A.rail.gateLen i := by
  have h := ports (P := A.P) (A.pose a) (A.gate i)
  rw [(A.gatePose a i).1,(A.gatePose a i).2.1] at h
  exact ⟨h.1,h.2,((A.pose a).length _ false).trans (A.gateLen i)⟩

private theorem chooseEnds (skip : Bool) (X Y R : Route) {n : ℤ}
    (eq : R = if skip then X else Y)
    (replacement : X.start = Y.start ∧ X.finish = Y.finish ∧ X.len = n)
    (original : Y.len = n) :
    R.start = Y.start ∧ R.finish = Y.finish ∧ R.len = n := by
  subst R
  cases skip
  · exact ⟨rfl,rfl,original⟩
  exact replacement

theorem testSame (u : Request A.n) :
    (A.testRun a u).start = ((A.pose a).path (A.testDisk u) true).start ∧
    (A.testRun a u).finish = ((A.pose a).path (A.testDisk u) true).finish ∧
    (A.testRun a u).len = (A.C.text (A.testDisk u)).s := by
  exact chooseEnds (A.F.skip a u)
    ((A.pose a).replacement (A.testDisk u) A.P.layerFit.1
      (A.P.layerFit.2.1.trans_eq (A.smallTest u).symm) A.P.layerFit.2.2.1 true)
    ((A.pose a).path (A.testDisk u) true) (A.testRun a u) rfl
    ((A.pose a).replace_ends _ A.P.layerFit.1
      (A.P.layerFit.2.1.trans_eq (A.smallTest u).symm) A.P.layerFit.2.2.1 true)
    ((A.pose a).length _ true)

theorem testEnds (u : Request A.n) :
    (A.testRun a u).start = (A.cellAt a u*A.P.step-A.P.port,A.altitude a u) ∧
    (A.testRun a u).finish = (A.cellAt a u*A.P.step+A.P.port,A.altitude a u) := by
  have h := ports (P := A.P) (A.pose a) (A.testDisk u)
  rw [(A.testPose a u).1,(A.testPose a u).2.1] at h
  exact ⟨(A.testSame a u).1.trans h.1,(A.testSame a u).2.1.trans h.2⟩

theorem supplyBox (i : Fin A.P.N) {z : Site} (h : (A.supplyRun a i).visits z) :
    |z.1-A.P.gate i| ≤ 2*A.P.M ∧
    -A.P.T-3*A.P.D.K-2*A.P.M ≤ z.2 ∧ z.2 ≤ -A.P.T ∧
    (z.2 = -A.P.T → z = (A.supplyRun a i).start ∨ z = (A.supplyRun a i).finish) := by
  have q := box (P := A.P) (A.pose a) (A.gate i) false h
  rw [(A.gatePose a i).1,(A.gatePose a i).2.1,A.large,ite_eq_right (by decide)] at q
  exact ⟨q.1,q.2.1.1,q.2.1.2,q.2.2⟩

theorem supplyBand (i : Fin A.P.N) {z : Site} (h : (A.supplyRun a i).visits z)
    (low : z.2 ≤ A.P.top) :
    A.bottom a i*A.P.step-A.P.step/4 ≤ z.1 ∧
    z.1 ≤ A.bottom a i*A.P.step+A.P.M+A.P.step/4 :=
  bottomBand (P := A.P) (A.pose a) (A.gate i) false i (A.bits a i) (A.large i)
    (A.gatePose a i).2.1 (A.gatePose a i).1 (A.gatePose a i).2.2 h low

end TriAPX.Patch.Single
