module
public import TriAPX.SpineTests

/-! Separate the serpentine path from the horizontal supply run,
the supply disks and the continuation to the east wall. -/
@[expose] public section
namespace TriAPX.Patch

namespace Dimensions
variable (P : Dimensions) {t : ℕ} {z : Site}

theorem entryX : P.innerFoot 0 = P.Z+30*P.M-10 := by
  have s : side 0 = true := by decide
  rw [innerFoot,P.turnX_eq (Nat.zero_le _)]
  simp only [s,ite_true,outward,Int.natCast_zero,mul_zero,add_zero]

theorem exitX : P.outerFoot (P.q+1) =
    P.Z+P.outward (P.q+1)+P.bandWidth (P.q+1)+10 := by
  rw [outerFoot,P.turnX_eq le_rfl]
  simp only [P.lastRight,ite_true]

theorem eastBound : P.Z+28*P.M < P.innerFoot 0 ∧ P.innerFoot 0 < P.outerFoot (P.q+1) ∧
    P.outerFoot (P.q+1) < P.east := by
  have u : P.outward 0 = 30*P.M := by simp [outward]
  have := P.turnGap (t := 0) (r := P.q+1) (by have := P.counts; omega)
  have := P.turnBound (t := P.q+1) le_rfl
  have := P.threshold
  have := P.bandSmall (P.q+1)
  rw [P.entryX,P.exitX,east]
  omega

theorem turnInside (h : t ≤ P.q+1) (m : (P.turnPath t).visits z) :
    -P.west < z.1 ∧ z.1 < P.east ∧ -P.H < z.2 ∧ z.2 ≤ -1 := by
  have a := P.zoneBounds h (P.byTurn h m)
  have b := (P.turnBox h m).2.2.1
  have := P.threshold
  rw [H]
  omega

theorem turnRight (h : t ≤ P.q+1) (m : (P.turnPath t).visits z) (x : 0 ≤ z.1) :
    P.innerFoot 0 ≤ z.1 ∧ z.1 ≤ P.outerFoot (P.q+1) := by
  have b := P.turnBox h m
  have := P.threshold
  have := P.bandSmall t
  have := P.turnBound h
  simp only [turnPos,P.turnX_eq h,orderX] at b
  rw [P.entryX,P.exitX]
  cases e : side t
  · simp only [e,Bool.false_eq_true,ite_false] at b
    omega
  simp only [e,ite_true] at b
  rcases eq_or_lt_of_le h with rfl|l
  · omega
  have g : t+2 ≤ P.q+1 := by
    simp only [side,decide_eq_true_eq] at e
    have := P.counts
    omega
  have := P.turnGap g
  have := P.bandSmall (P.q+1)
  omega

end Dimensions

namespace Single
variable (A : Single) (a : Assignment A.v) {z : Site}

theorem serpentInside (m : (A.serpent a).visits z) :
    -A.P.west < z.1 ∧ z.1 < A.P.east ∧ -A.P.H < z.2 ∧ z.2 ≤ -1 := by
  rcases A.serpentParts a m with ⟨_,h,p⟩|⟨_,_,p⟩
  · exact A.P.turnInside h p
  have g := A.legInside a p
  exact ⟨g.1,g.2.1,g.2.2.1,g.2.2.2.1⟩

theorem serpentSupply (m : (A.serpent a).visits z) (i : Fin A.P.N) :
    ¬(A.supplyRun a i).visits z := by
  rcases A.serpentParts a m with ⟨_,h,p⟩|⟨_,_,p⟩
  · exact A.turnSupply a h p i
  exact A.legSupply a p i

theorem serpentHigh (m : (A.serpent a).visits z) (y : -A.P.T ≤ z.2) :
    z.1 < -28*A.P.M ∨ A.P.Z+28*A.P.M < z.1 := by
  rcases A.serpentParts a m with ⟨_,h,p⟩|⟨_,h,p⟩
  · exact (A.P.zoneBounds h (A.P.byTurn h p)).2.2
  rcases A.legHigh a h p y with k|k
  · exact (A.P.zoneBounds (h.trans (Nat.le_succ _)) (A.P.byOuter y k)).2.2
  exact (A.P.zoneBounds (Nat.succ_le_succ h) (A.P.byInner y k)).2.2

theorem serpentRight (m : (A.serpent a).visits z) (x : 0 ≤ z.1) (y : z.2 = -1) :
    A.P.innerFoot 0 ≤ z.1 ∧ z.1 ≤ A.P.outerFoot (A.P.q+1) := by
  rcases A.serpentParts a m with ⟨_,h,p⟩|⟨t,h,p⟩
  · exact A.P.turnRight h p x
  have g := (A.legInside a p).2.2.2.2 y
  rw [(A.legEnds a h).1,(A.legEnds a h).2] at g
  rcases g with e|e
  · have u := h.trans (Nat.le_succ _)
    exact A.P.turnRight u ⟨_,(A.P.turnPath t).nonneg,le_rfl,
      (A.P.turnEnds u).2.trans e.symm⟩ x
  have u := Nat.succ_le_succ h
  exact A.P.turnRight u ⟨0,le_rfl,(A.P.turnPath (t+1)).nonneg,
    (A.P.turnEnds u).1.trans e.symm⟩ x

end Single
end TriAPX.Patch
