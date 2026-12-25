module
public import TriAPX.MarkerPair

/-! Above the supply level the only sites on a row are on one of its
two leads. Their horizontal distance from the foot is at most the depth. -/
@[expose] public section
namespace TriAPX.Patch

def byFoot (z : Site) (x : ℤ) := |z.1-x| ≤ -1-z.2

namespace Dimensions
variable (P : Dimensions)

theorem threshold : 100 ≤ P.T ∧ P.T ≤ P.M :=
  ⟨(P.turns.short true P.spacing.2.2.2).1,P.buffer.2.2.2.2⟩

theorem floorHigh {z : Site} (m : P.floorPath.visits z) (y : -P.T ≤ z.2) :
    byFoot z P.floorPath.start.1 ∨ byFoot z P.floorPath.finish.1 := by
  rw [P.floorEnds.1,P.floorEnds.2]
  simp only [byFoot,abs_le]
  have := P.threshold
  have := P.floorRoom.2.2.2.2.2.2
  rcases P.floorParts m with h|h|h <;> omega

end Dimensions

namespace Single
open Dimensions
variable {A : Single} {a : Assignment A.v} {B : A.P.Program A.C} {z : Site}

theorem stripLow (r : A.P.Lane) (h : (A.strip a r).path.visits z) :
    z.2 < -A.P.T := by
  have := A.P.threshold
  rcases A.stripSites a r h with ⟨e,_⟩|⟨j,_,_,p⟩
  · have := (A.P.inside (r.valid.2.trans (Nat.le_succ _))).2.1
    omega
  have u := ((A.window a r j).range ((A.plug a r j).zone p)).2.2
  have := A.P.bandSize.2.2
  have := A.P.D.scales
  split at u <;> omega

namespace Assigned
variable (D : A.Assigned a B)

theorem belowSupply (m : D.body.path.visits z) : z.2 < -A.P.T := by
  rcases D.bodyCases m with ⟨_,_,s⟩|⟨_,_,u⟩
  · exact stripLow B.r s
  have := (A.P.inside (B.r.valid.2.trans (Nat.le_succ _))).2.1
  have := A.P.threshold
  omega

theorem runHigh (m : D.run.visits z) (y : -A.P.T ≤ z.2) :
    byFoot z D.run.start.1 ∨ byFoot z D.run.finish.1 := by
  have e : byFoot z B.r.left ∨ byFoot z B.r.right := by
    rcases D.walk.parts (D.walkSites.mp m) with h|h|h
    · have v : z.1 = B.r.left ∧ A.P.height B.r.i ≤ z.2 ∧ z.2 ≤ -1 := D.walk.downSites h
      left; rw [byFoot,abs_le]; omega
    · exact (y.not_gt (D.belowSupply h)).elim
    have v : z.1-z.2 = B.r.right+1 ∧ A.P.height B.r.i ≤ z.2 ∧ z.2 ≤ -1 ∧
        B.r.right+A.P.height B.r.i+1 ≤ z.1 ∧ z.1 ≤ B.r.right := D.walk.diagonal h
    right; rw [byFoot,abs_le]; omega
  rw [D.runEnds.1,D.runEnds.2]
  split
  · exact e.symm
  exact e

end Assigned

variable (A a)

theorem legHigh {t : ℕ} (h : t ≤ A.P.q) (m : (A.leg a t).visits z) (y : -A.P.T ≤ z.2) :
    byFoot z (A.P.outerFoot t) ∨ byFoot z (A.P.innerFoot (t+1)) := by
  have g : byFoot z (A.leg a t).start.1 ∨ byFoot z (A.leg a t).finish.1 := by
    unfold leg at m ⊢
    split at m <;> rename_i k
    · rw [dite_eq_left k]
      exact (A.assignment a ⟨t,k⟩).runHigh m y
    rw [dite_eq_right k]
    exact A.P.floorHigh m y
  rw [(A.legEnds a h).1,(A.legEnds a h).2] at g
  exact g

end Single
end TriAPX.Patch
