module
public import TriAPX.SweepMarkers

/-! Two vertical leads join the swept interior to the lower rows
of the rotated B patch and the A patch. -/
@[expose] public section
namespace TriAPX
namespace Route
variable (x : ℤ) {y z : ℤ} (h : y ≤ z)

def north : Route where
  len := z-y
  atTime t := (x,y+t)
  nonneg := sub_nonneg.mpr h
  step := by intros; simp [Adj,dirs]
  simple := by intros; simp_all

theorem northEnds : (north x h).start = (x,y) ∧ (north x h).finish = (x,z) := by
  simp [north,start,finish]

theorem northSites {p : Site} (m : (north x h).visits p) :
    p.1 = x ∧ y ≤ p.2 ∧ p.2 ≤ z := by
  obtain ⟨i,l,r,rfl⟩ := m
  change i ≤ z-y at r
  change x = x ∧ y ≤ y+i ∧ y+i ≤ z
  exact ⟨rfl,by omega,by omega⟩

end Route

namespace Patch.Dimensions
variable (P : Dimensions)

def sweepIn := Route.north (-c 1 P.k)
  (show -(P.R-1)-P.K ≤ -(P.R-1) by have := P.frame; omega)
def sweepOut := Route.north (P.R/2+c 0 P.k)
  (show P.R-1 ≤ P.R-1+P.K by have := P.frame; omega)

theorem beforeSweep :
    P.sweepIn.start = (-c 1 P.k,-(P.R-1)-P.K) ∧
    P.sweepIn.finish = (-c 1 P.k,-(P.R-1)) := Route.northEnds _ _

theorem afterSweep :
    P.sweepOut.start = (P.R/2+c 0 P.k,P.R-1) ∧
    P.sweepOut.finish = (P.R/2+c 0 P.k,P.R-1+P.K) := Route.northEnds _ _

theorem sweepInSites {p : Site} (m : P.sweepIn.visits p) :
    p.1 = -c 1 P.k ∧ -(P.R-1)-P.K ≤ p.2 ∧ p.2 ≤ -(P.R-1) :=
  Route.northSites _ _ m

theorem sweepOutSites {p : Site} (m : P.sweepOut.visits p) :
    p.1 = P.R/2+c 0 P.k ∧ P.R-1 ≤ p.2 ∧ p.2 ≤ P.R-1+P.K :=
  Route.northSites _ _ m

theorem sweepLeads : P.sweepIn.len = P.K ∧ P.sweepOut.len = P.K := by
  simp only [sweepIn,sweepOut,Route.north]
  constructor <;> ring

end Patch.Dimensions
end TriAPX
