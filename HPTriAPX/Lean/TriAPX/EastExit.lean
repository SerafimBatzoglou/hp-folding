module
public import TriAPX.SpineBounds

/-! The last straight segment reaches the right boundary of the
notch. This completes the part of the insert from turn zero onward. -/
@[expose] public section
namespace TriAPX.Patch
namespace Dimensions
variable (P : Dimensions)

def exitRun := Across.flat (-1) P.eastBound.2.2.le

theorem exitSites {z : Site} (m : P.exitRun.path.visits z) :
    P.outerFoot (P.q+1) ≤ z.1 ∧ z.1 ≤ P.east ∧ z.2 = -1 :=
  Across.flatSites P.eastBound.2.2.le m

theorem outerPos : 0 < P.outerFoot (P.q+1) := by
  have := P.distances.2.1
  have := P.threshold
  have := P.eastBound
  omega

end Dimensions

namespace Single
variable (A : Single) (a : Assignment A.v) {z : Site}

theorem meetExit : (A.serpent a).Meets A.P.exitRun.path where
  edge := (A.serpentEnds a).2.trans A.P.exitRun.start.symm
  overlap z m n := by
    obtain ⟨l,_,y⟩ := A.P.exitSites n
    have p := A.serpentRight a m (A.P.outerPos.le.trans l) y
    rw [(A.serpentEnds a).2]
    exact Prod.ext (le_antisymm p.2 l) y

def backPath := (A.serpent a).append A.P.exitRun.path (A.meetExit a)

theorem backEnds :
    (A.backPath a).start = (A.P.innerFoot 0,-1) ∧
    (A.backPath a).finish = (A.P.east,-1) := by
  rw [backPath,Route.append_start,Route.append_finish]
  exact ⟨(A.serpentEnds a).1,A.P.exitRun.finish⟩

theorem backLen : A.serpStart+(A.backPath a).len = A.rail.finish := by
  change A.serpStart+((A.serpent a).len+(A.P.east-A.P.outerFoot (A.P.q+1))) = _
  rw [←add_assoc,A.serpentLen,A.rail.exitTime]

theorem backInside (m : (A.backPath a).visits z) :
    -A.P.west < z.1 ∧ z.1 ≤ A.P.east ∧ -A.P.H < z.2 ∧ z.2 ≤ -1 ∧
    (z.1 = A.P.east → z.2 = -1) := by
  rw [backPath,Route.append_visits] at m
  rcases m with p|p
  · have := A.serpentInside a p; omega
  have := A.P.exitSites p
  have := A.P.outerPos
  have := A.P.threshold
  have := A.P.distances.1
  rw [Dimensions.H]
  omega

theorem backHigh (m : (A.backPath a).visits z) (x : 0 ≤ z.1) (y : -A.P.T ≤ z.2) :
    A.P.Z+28*A.P.M < z.1 ∧ (z.2 = -1 → A.P.innerFoot 0 ≤ z.1) := by
  rw [backPath,Route.append_visits] at m
  rcases m with p|p
  · have := A.serpentHigh a p y
    have := A.P.threshold
    exact ⟨by omega,fun h => (A.serpentRight a p x h).1⟩
  have := A.P.exitSites p
  have := A.P.eastBound
  omega

theorem backSupply (m : (A.backPath a).visits z) (i : Fin A.P.N) :
    ¬(A.supplyRun a i).visits z := by
  rw [backPath,Route.append_visits] at m
  rcases m with p|p
  · exact A.serpentSupply a p i
  intro n
  have := (A.P.exitSites p).2.2
  have := (A.supplyBox a i n).2.2.1
  have := A.P.threshold
  omega

theorem backRead {s : ℤ} {p : Site}
    (g : 0 ≤ s ∧ s ≤ (A.serpent a).len ∧ (A.serpent a).atTime s = p) :
    0 ≤ s ∧ s ≤ (A.backPath a).len ∧ (A.backPath a).atTime s = p := by
  refine ⟨g.1,g.2.1.trans (le_add_of_nonneg_right A.P.exitRun.path.nonneg),?_⟩
  rw [backPath,Route.earlier _ _ _ g.2.1,g.2.2]

theorem backMarker {f : Bool} {i : ℕ} (b : A.P.initial f ≤ i) (c : i < A.P.count f)
    {s : ℤ} (l : 0 ≤ s) (r : s ≤ Strip.steps (markLabel A.P.count f i)) :
    let t := A.rail.tick f i-A.serpStart+s
    0 ≤ t ∧ t ≤ (A.backPath a).len ∧ (A.backPath a).atTime t = A.P.markAt f false i s :=
  A.backRead a (A.serpentMarker a b c l r)

theorem backTest (u : Formula.Request A.n) {s : ℤ} (l : 0 ≤ s)
    (r : s ≤ (A.C.text (A.testDisk u)).s) :
    let t := (A.U.first (A.testDisk u) : ℤ)-A.serpStart+s
    0 ≤ t ∧ t ≤ (A.backPath a).len ∧
      (A.backPath a).atTime t = (A.diskRun a (A.testDisk u)).atTime s :=
  A.backRead a (A.serpentTest a u l r)

end Single
end TriAPX.Patch
