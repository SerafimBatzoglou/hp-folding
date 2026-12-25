module
public import TriAPX.SupplyBuild

/-! A single simple insert from the slit through the upper supply
and all the rows to the east wall. This is in near-to-far order. -/
@[expose] public section
namespace TriAPX.Patch.Single
open Dimensions
variable (A : Single) (a : Assignment A.v) {z : Site}

theorem supplyParts (m : (A.supplyPath a).visits z) :
    (0 < z.1 ∧ z.1 ≤ A.P.innerFoot 0 ∧ -A.P.T ≤ z.2 ∧ z.2 ≤ -1 ∧
      (z.1 ≤ A.P.Z+28*A.P.M ∨ z.2 = -1)) ∨
    (∃ i, (A.supplyRun a i).visits z) := by
  rw [supplyPath,Route.append_visits] at m
  have u := A.P.dockBounds le_rfl
  have := A.P.threshold
  rcases m with h|h
  · rcases (A.gatesDone a).sites h with p|⟨_,i,_,p⟩
    · have := A.P.eastBound.1
      left; omega
    exact Or.inr ⟨i,p⟩
  have b := A.P.finalRise.sites h
  exact Or.inl ⟨u.1.trans_le b.1,b.2.1,b.2.2.1,b.2.2.2.1,A.P.finalSites h⟩

theorem supplyInside (m : (A.supplyPath a).visits z) :
    0 < z.1 ∧ z.1 < A.P.east ∧ -A.P.H < z.2 ∧ z.2 ≤ -1 := by
  have := A.P.threshold
  have := A.P.eastBound
  rw [H]
  rcases A.supplyParts a m with p|⟨i,p⟩
  · omega
  have g := A.supplyBox a i p
  rw [abs_le] at g
  have := A.P.gateBounds i.isLt
  have := A.P.tiny.2.2.1
  omega

theorem meetsBack : (A.supplyPath a).Meets (A.backPath a) where
  edge := (A.supplyPathEnds a).2.trans (A.backEnds a).1.symm
  overlap z m n := by
    rcases A.supplyParts a m with ⟨x,b,y,_,e⟩|⟨i,p⟩
    · have u := A.backHigh a n x.le y
      have k := e.resolve_left u.1.not_ge
      rw [(A.supplyPathEnds a).2]
      exact Prod.ext (le_antisymm b (u.2 k)) k
    exact (A.backSupply a n i p).elim

def insertPath := (A.supplyPath a).append _ (A.meetsBack a)

theorem insertEnds :
    (A.insertPath a).start = (c 0 A.P.k,-1) ∧ (A.insertPath a).finish = (A.P.east,-1) := by
  rw [insertPath,Route.append_start,Route.append_finish]
  exact ⟨(A.supplyPathEnds a).1,(A.backEnds a).2⟩

theorem insertSites (m : (A.insertPath a).visits z) :
    -A.P.west < z.1 ∧ z.1 ≤ A.P.east ∧ -A.P.H < z.2 ∧ z.2 ≤ -1 ∧
    (z.1 = A.P.east → z.2 = -1) := by
  rw [insertPath,Route.append_visits] at m
  rcases m with p|p
  · have := A.P.distances.1
    have := A.P.threshold
    have := A.supplyInside a p
    omega
  exact A.backInside a p

theorem insertLen : (A.insertPath a).len = A.rail.finish := by
  change (A.supplyPath a).len+(A.backPath a).len = _
  rw [A.supplyPathLen,A.backLen]

theorem insertSize : (A.insertPath a).len = (A.rail.J.data.s : ℤ) := by
  rw [A.insertLen]
  exact (Int.toNat_of_nonneg ((A.insertPath a).nonneg.trans_eq (A.insertLen a))).symm

end TriAPX.Patch.Single
