module
public import TriAPX.SupplyStages

/-! Reconcile the actual duration of every connector with the
absolute near-to-far times of its anchor and following disk. -/
@[expose] public section
namespace TriAPX.Patch.Dimensions
open Finset
variable (P : Dimensions) (i : Fin P.N)

theorem gateApproachLen : (P.toGate i).path.len =
    P.supply i-P.dock i+2*(P.T-1)+2*P.stripWidth true i+20 := by
  rw [toGate,Ascent.archLen,Ascent.length]
  have e : (P.markerAscent i).upper.path = P.supplyMark i := rfl
  have p : (P.markerAscent i).y = P.supply i-10 := rfl
  rw [e,p,P.supplyLength]
  ring

theorem finalRiseLen : P.finalRise.path.len =
    P.innerFoot 0-P.dock P.N+(P.T-1) := by
  rw [Ascent.length]
  have e : P.finalRise.upper.path.len = P.innerFoot 0-P.finalRise.y := rfl
  rw [e]; ring

namespace Rail
variable {P} (R : Rail P)

def dockTime (k : ℕ) := P.dock k-c 0 P.k+(P.T-1)+R.delay k

theorem firstDock : R.dockTime 0 = P.T-1 := by simp [dockTime,dock,delay]

theorem atGate : R.dockTime i+(P.toGate i).path.len = R.enter i := by
  rw [P.gateApproachLen,dockTime,enter,supplyTime]
  ring

theorem pastGate (k : ℕ) : R.enter k+R.gateLen k = R.dockTime (k+1) := by
  rw [enter,supplyTime,dockTime,dock,delay,delay,sum_range_succ,extra,supply]
  ring

theorem lastDock : R.dockTime P.N+P.finalRise.path.len = R.turnStart 0 := by
  rw [P.finalRiseLen,P.entryX,turnStart,R.firstTime,dockTime,base]
  ring

theorem gateMark {s : ℤ} (l : 0 ≤ s) (r : s ≤ Strip.steps (markLabel P.count true i)) :
    let t := R.supplyTime i - R.dockTime i + s
    0 ≤ t ∧ t ≤ (P.toGate i).path.len ∧
    (P.toGate i).path.atTime t = P.markAt true false i s := by
  have g := P.supplyTrace i l r
  have p := g.2.1
  rw [P.supplyLength] at p
  have y : (P.markerAscent i).y = P.supply i-10 := rfl
  have e : R.supplyTime i - R.dockTime i + s =
      (P.markerAscent i).y-P.dock i+(P.T-1)+(10+s) := by
    rw [y,supplyTime,dockTime]; ring
  have := P.firstRise i.isLt
  have := P.threshold
  dsimp only
  rw [e]
  refine ⟨by rw [y]; omega,by rw [y,P.gateApproachLen]; omega,?_⟩
  exact ((P.markerAscent i).archRead (show P.gate i-P.port-10 < P.gate i-P.port by omega)
    g.1 g.2.1).trans g.2.2

end Rail
end TriAPX.Patch.Dimensions
