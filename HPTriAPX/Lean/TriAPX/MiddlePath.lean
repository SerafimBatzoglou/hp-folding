module
public import TriAPX.SweepLeads

/-! The entire G connector of the third frame including the two
vertical leads and the reversed sweep with its insert. -/
@[expose] public section
namespace TriAPX.Patch.Single
variable (A : Single) (a : Assignment A.v)

theorem intoSweep : A.P.sweepIn.Meets (A.sweptPath a) where
  edge := A.P.beforeSweep.2.trans (A.sweptEnds a).1.symm
  overlap z m n := by
    have g := A.P.sweepInSites m
    have e := (gauge_le.mp (A.sweptInside a n)).2.1
    rw [A.P.beforeSweep.2]
    exact Prod.ext g.1 (le_antisymm g.2.2 e.1)

def firstSweep := A.P.sweepIn.append _ (A.intoSweep a)

theorem outOfSweep : (A.firstSweep a).Meets A.P.sweepOut where
  edge := by rw [firstSweep,Route.append_finish,(A.sweptEnds a).2,A.P.afterSweep.1]
  overlap z m n := by
    have g := A.P.sweepOutSites n
    rw [firstSweep,Route.append_finish,(A.sweptEnds a).2]
    rw [firstSweep,Route.append_visits] at m
    rcases m with p|p
    · have := A.P.sweepInSites p
      have := A.P.radius.2.2.2.2.2
      have := A.P.threshold
      omega
    have e := (gauge_le.mp (A.sweptInside a p)).2.1
    exact Prod.ext g.1 (le_antisymm e.2 g.2.1)

def middlePath := (A.firstSweep a).append _ (A.outOfSweep a)

theorem middleEnds :
    (A.middlePath a).start = (-c 1 A.P.k,-(A.P.R-1)-A.P.K) ∧
    (A.middlePath a).finish = (A.P.R/2+c 0 A.P.k,A.P.R-1+A.P.K) := by
  rw [middlePath,Route.append_start,Route.append_finish,firstSweep,Route.append_start]
  exact ⟨A.P.beforeSweep.1,A.P.afterSweep.2⟩

theorem middleSites {z : Site} (m : (A.middlePath a).visits z) :
    (z.1 = -c 1 A.P.k ∧ -(A.P.R-1)-A.P.K ≤ z.2 ∧ z.2 ≤ -(A.P.R-1)) ∨
    gauge z ≤ A.P.R-1 ∨
    (z.1 = A.P.R/2+c 0 A.P.k ∧ A.P.R-1 ≤ z.2 ∧ z.2 ≤ A.P.R-1+A.P.K) := by
  rw [middlePath,Route.append_visits,firstSweep,Route.append_visits] at m
  rcases m with (h|h)|h
  · exact Or.inl (A.P.sweepInSites h)
  · exact Or.inr (Or.inl (A.sweptInside a h))
  exact Or.inr (Or.inr (A.P.sweepOutSites h))

def middleStart := (A.rail.J.M.finish 1 false : ℤ)

theorem middleClock : A.middleStart+(A.middlePath a).len = A.rail.J.M.ar := by
  change A.middleStart+(A.P.sweepIn.len+(A.sweptPath a).len+A.P.sweepOut.len) = _
  rw [A.P.sweepLeads.1,A.P.sweepLeads.2,←add_assoc,←add_assoc]
  exact A.sweepEnd a

theorem middleLen : (A.middlePath a).len = A.rail.J.M.G :=
  eq_sub_of_add_eq' (A.middleClock a)

theorem middleRead {s : ℤ} {z : Site}
    (m : (A.sweptPath a).Shows (s-A.sweepStart) z) :
    (A.middlePath a).Shows (s-A.middleStart) z := by
  have g := (m.add (A.intoSweep a)).keep (A.outOfSweep a)
  have e : A.P.sweepIn.len+(s-A.sweepStart) = s-A.middleStart := by
    rw [A.P.sweepLeads.1,sweepStart,middleStart]
    ring
  rw [e] at g
  exact g

theorem middleMark (b : A.P.anchors.Key) {s : ℤ} (l : 0 ≤ s)
    (r : s ≤ Strip.steps (A.P.anchors.tag b)) :
    (A.middlePath a).Shows ((A.rail.J.inner b : ℤ)-1+s-A.middleStart)
      (A.P.markerSite b false s) :=
  A.middleRead a (A.sweptMark a b l r)

theorem middleDisk (x : A.C.Id) (ok : x ∉ A.released a) {s : ℤ}
    (l : 0 ≤ s) (r : s ≤ (A.C.text x).s) :
    (A.middlePath a).Shows ((A.U.start x : ℤ)+s-A.middleStart)
      (((A.framePose a).path x (A.U.layout.rev x)).atTime s) :=
  A.middleRead a (A.sweptDisk a x ok l r)

end TriAPX.Patch.Single
