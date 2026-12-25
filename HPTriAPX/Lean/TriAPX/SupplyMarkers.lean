module
public import TriAPX.TurnWalk

/-! The single anchor over each gate. Include both ten-step margins
so that the vertical leads can meet the visit only at its endpoints. -/
@[expose] public section
namespace TriAPX.Patch.Dimensions
variable (P : Dimensions) (i : Fin P.N)

theorem supplyIndex : i.val < P.count true :=
  i.isLt.trans (P.initialLt true)

def supplyGroup := P.oneMark true (P.supplyIndex i)
def supplyMark := (P.supplyGroup i).path false

theorem supplyLoc : (P.supplyGroup i).loc 0 = P.supply i := by
  simp only [Group.loc,Group.x,supplyGroup,oneMark,orderX,relative,
    ite_true,Nat.add_zero]
  exact ite_eq_left i.isLt

theorem supplyEnds :
    (P.supplyMark i).start = (P.supply i-10,-1) ∧
    (P.supplyMark i).finish = (P.gate i-P.port-10,-1) := by
  have e := (P.supplyGroup i).pathEnds false
  have w : (P.supplyGroup i).span = P.stripWidth true i := (P.oneSize true (P.supplyIndex i)).1
  rw [P.supplyLoc,w] at e
  have g : P.supply i+P.stripWidth true i+10 = P.gate i-P.port-10 := by
    rw [supply]; ring
  have f : (P.supplyGroup i).f = true := rfl
  rw [g,f] at e
  simpa only [orderX,ite_true,wallY,Bool.false_eq_true,ite_false,supplyMark] using e

theorem supplyLength : (P.supplyMark i).len = 2*P.stripWidth true i+20 := by
  rw [supplyMark,Group.pathLen,supplyGroup,(P.oneSize true (P.supplyIndex i)).2.1]

theorem supplySites {z : Site} (m : (P.supplyMark i).visits z) :
    P.supply i-10 ≤ z.1 ∧ z.1 ≤ P.gate i-P.port-10 ∧
    (-2 ≤ z.2 ∧ z.2 ≤ -1) ∧
    (z.2 ≠ -1 → P.supply i ≤ z.1 ∧ z.1 ≤ P.gate i-P.port-20) := by
  have u := (P.supplyGroup i).pathBox false m
  have w : (P.supplyGroup i).span = P.stripWidth true i := (P.oneSize true (P.supplyIndex i)).1
  have f : (P.supplyGroup i).f = true := rfl
  rw [P.supplyLoc,w,f] at u
  simp only [orderX,wallY,ite_true,Bool.false_eq_true,ite_false,supply] at u ⊢
  omega

theorem supplyTrace {s : ℤ} (l : 0 ≤ s) (r : s ≤ Strip.steps (markLabel P.count true i)) :
    0 ≤ 10+s ∧ 10+s ≤ (P.supplyMark i).len ∧
    (P.supplyMark i).atTime (10+s) = P.markAt true false i s := by
  have h : 0 < (P.supplyGroup i).n := (P.supplyGroup i).pos
  have v := (P.supplyGroup i).pathTrace false h l r
  have u := (P.supplyGroup i).pathWindow false h l r
  have e : (P.supplyGroup i).arrival 0 = 0 := (P.oneSize true (P.supplyIndex i)).2.2
  rw [e,add_zero] at v u
  exact ⟨u.1,u.2,v⟩

end TriAPX.Patch.Dimensions
