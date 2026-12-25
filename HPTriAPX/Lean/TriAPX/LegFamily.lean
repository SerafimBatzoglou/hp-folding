module
public import TriAPX.LegClock

/-! The intervening legs of the serpentine path, including its floor. -/
@[expose] public section
namespace TriAPX.Patch.Single
variable (A : Single) (a : Assignment A.v) {t u : ℕ} {z : Site}

def leg (t : ℕ) : Route :=
  if h : t < A.P.q then A.rowRun a ⟨t,h⟩ else A.P.floorPath

theorem ordinaryLeg (h : t < A.P.q) : A.leg a t = A.rowRun a ⟨t,h⟩ :=
  dite_eq_left h

theorem floorLeg : A.leg a A.P.q = A.P.floorPath :=
  dite_eq_right (lt_irrefl _)

theorem legEnds (h : t ≤ A.P.q) :
    (A.leg a t).start = (A.P.outerFoot t,-1) ∧
    (A.leg a t).finish = (A.P.innerFoot (t+1),-1) := by
  rcases lt_or_eq_of_le h with l|rfl
  · rw [A.ordinaryLeg a l,A.P.singleOuter l]
    exact A.endpoints a ⟨t,l⟩
  rw [A.floorLeg a,A.P.floorFeet.1,A.P.floorFeet.2]
  exact A.P.floorEnds

theorem legLength (t : ℕ) : (A.leg a t).len = A.rail.legLen t := by
  unfold leg Dimensions.Rail.legLen
  split
  · exact A.rowTime a _
  exact A.P.floorLen

theorem legInside (h : (A.leg a t).visits z) :
    -A.P.west < z.1 ∧ z.1 < A.P.east ∧ -A.P.H < z.2 ∧ z.2 ≤ -1 ∧
    (z.2 = -1 → z = (A.leg a t).start ∨ z = (A.leg a t).finish) := by
  unfold leg at h ⊢
  split at h <;> rename_i k
  · rw [dite_eq_left k]; exact A.rowBoundsAt a _ h
  rw [dite_eq_right k]; exact A.P.floorInside h

theorem legDisjoint (l : t < u) (r : u ≤ A.P.q)
    (h : (A.leg a t).visits z) (k : (A.leg a u).visits z) : False := by
  rw [A.ordinaryLeg a (l.trans_le r)] at h
  rcases lt_or_eq_of_le r with g|rfl
  · rw [A.ordinaryLeg a g] at k
    exact A.rowDisjoint a (Fin.ne_of_val_ne l.ne) h k
  rw [A.floorLeg] at k
  exact A.floorRow a k _ h

theorem legSupply (h : (A.leg a t).visits z) (i : Fin A.P.N) :
    ¬(A.supplyRun a i).visits z := by
  unfold leg at h
  split at h
  · exact A.rowSupply a h i
  exact A.floorSupply a h i

theorem legTest (x : Formula.Request A.n) {s : ℤ} (l : 0 ≤ s)
    (h : s ≤ (A.C.text (A.testDisk x)).s) :
    (A.leg a (A.rowOf x)).atTime
        ((A.U.first (A.testDisk x) : ℤ)-A.rail.legTime (A.rowOf x)+s) =
      (A.diskRun a (A.testDisk x)).atTime s := by
  rw [A.ordinaryLeg a (A.rowOf x).isLt,A.rail.oldTime (A.rowOf x).isLt]
  exact A.rowTest a x l h

end TriAPX.Patch.Single
