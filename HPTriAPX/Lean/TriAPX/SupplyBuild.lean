module
public import TriAPX.SupplyNext

/-! Exact traces in the prefix after any number of gates. -/
@[expose] public section
namespace TriAPX.Patch.Single
open Dimensions
variable {A : Single} {a : Assignment A.v}

namespace Prefix
variable (i : Fin A.P.N) (B : A.Prefix a i)

-- Reassociate the three clock variables before substituting the route.
private theorem offsetRead {X Y : Route} {s t u : ℤ} {p : Site}
    (h : X.Meets Y) (d : X.len = t)
    (m : 0 ≤ s-t+u ∧ s-t+u ≤ Y.len ∧ Y.atTime (s-t+u) = p) :
    (X.append Y h).Shows (s+u) p := by
  apply Route.Shows.atOffset _ h d
  rw [add_sub_right_comm]
  exact m

theorem markerRead {s : ℤ} (l : 0 ≤ s) (r : s ≤ Strip.steps (markLabel A.P.count true i)) :
    (B.across i).Shows (A.rail.supplyTime i+s) (A.P.markAt true false i s) := by
  exact offsetRead (s := A.rail.supplyTime i) (u := s) (B.reach i) B.len
    (A.rail.gateMark i l r)

theorem diskRead {s : ℤ} (l : 0 ≤ s) (r : s ≤ (A.supplyRun a i).len) :
    ((B.across i).append _ (B.meetsGate i)).Shows (A.rail.enter i+s)
      ((A.supplyRun a i).atTime s) := by
  rw [← B.acrossLen i]
  exact Route.Shows.add ⟨l,r,rfl⟩ (B.meetsGate i)

def more : A.Prefix a (i.val+1) where
  path := (B.across i).append _ (B.meetsGate i)
  start := by rw [Route.append_start,across,Route.append_start,B.start]
  finish := by rw [Route.append_finish,(A.supplyEnds a i).2.1,dock]
  len := by
    change (B.across i).len+(A.supplyRun a i).len = _
    rw [B.acrossLen,(A.supplyEnds a i).2.2,A.rail.pastGate]
  sites m := B.nextSites i m
  marker j h s l r := by
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ h) with p|p
    · exact ((B.marker j p s l r).keep (B.reach i)).keep (B.meetsGate i)
    obtain rfl := Fin.ext p
    exact (B.markerRead j l r).keep (B.meetsGate j)
  gate j h s l r := by
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ h) with p|p
    · exact ((B.gate j p s l r).keep (B.reach i)).keep (B.meetsGate i)
    obtain rfl := Fin.ext p
    exact B.diskRead j l r

end Prefix

variable (A a)

def gatePrefix : (i : ℕ) → i ≤ A.P.N → A.Prefix a i
  | 0, _ => A.slitDown a
  | i+1, h => (gatePrefix i (by omega)).more ⟨i,h⟩

def gatesDone := A.gatePrefix a A.P.N le_rfl

theorem finalJoin : (A.gatesDone a).path.Meets A.P.finalRise.path := by
  apply (A.gatesDone a).attach A.P.finalRise.ends.1
  intro z h
  have g := A.P.finalRise.sites h
  exact ⟨g.1,g.2.2.1,g.2.2.2.2.1⟩

def supplyPath := (A.gatesDone a).path.append _ (A.finalJoin a)

theorem supplyPathEnds :
    (A.supplyPath a).start = (c 0 A.P.k,-1) ∧
    (A.supplyPath a).finish = (A.P.innerFoot 0,-1) := by
  rw [supplyPath,Route.append_start,Route.append_finish]
  exact ⟨(A.gatesDone a).start,A.P.finalRise.ends.2⟩

theorem supplyPathLen : (A.supplyPath a).len = A.serpStart := by
  change (A.gatesDone a).path.len+A.P.finalRise.path.len = _
  rw [(A.gatesDone a).len,A.rail.lastDock]
  rfl

theorem supplyPathMark (i : Fin A.P.N) {s : ℤ} (l : 0 ≤ s)
    (r : s ≤ Strip.steps (markLabel A.P.count true i)) :
    (A.supplyPath a).Shows (A.rail.supplyTime i+s) (A.P.markAt true false i s) :=
  ((A.gatesDone a).marker i i.isLt s l r).keep (A.finalJoin a)

theorem supplyPathDisk (i : Fin A.P.N) {s : ℤ} (l : 0 ≤ s)
    (r : s ≤ (A.C.text (A.gate i)).s) :
    (A.supplyPath a).Shows ((A.U.first (A.gate i) : ℤ)+s)
      ((A.diskRun a (A.gate i)).atTime s) := by
  have e : (A.U.first (A.gate i) : ℤ) = A.rail.enter i :=
    (A.installed.read A.facing _).trans (A.gateStart i)
  rw [e,A.runGate]
  rw [A.gateLen] at r
  exact ((A.gatesDone a).gate i i.isLt s l (r.trans_eq (A.supplyEnds a i).2.2.symm)).keep
    (A.finalJoin a)

end TriAPX.Patch.Single
