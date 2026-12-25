module
public import TriAPX.TurnZones

/-! At height -2 a lead moves at most one step from its foot, while
a marker excursion is at least ten steps inward from either foot. -/
@[expose] public section
namespace TriAPX.Patch
namespace Dimensions
variable (P : Dimensions) {t : ℕ} {z : Site}

theorem nearLead (h : t ≤ P.q+1) (m : (P.turnPath t).visits z) :
    -P.T ≤ z.2 := by
  have := (P.turnBox h m).2.2.1
  have := P.threshold
  omega

theorem onlyInner (h : t ≤ P.q+1) (m : (P.turnPath t).visits z)
    (k : byFoot z (P.innerFoot t)) : z = (P.innerFoot t,-1) := by
  have b := P.turnBox h m
  simp only [turnPos,orderX] at b
  rw [byFoot,abs_le,innerFoot] at k
  simp only [Prod.ext_iff,innerFoot]
  split_ifs at b k ⊢ <;> omega

theorem onlyOuter (h : t ≤ P.q+1) (m : (P.turnPath t).visits z)
    (k : byFoot z (P.outerFoot t)) : z = (P.outerFoot t,-1) := by
  have b := P.turnBox h m
  simp only [turnPos,orderX] at b
  rw [byFoot,abs_le,outerFoot] at k
  simp only [Prod.ext_iff,outerFoot]
  split_ifs at b k ⊢ <;> omega

end Dimensions

namespace Single
variable (A : Single) (a : Assignment A.v) {t u : ℕ} {z : Site}

theorem meetTurn (g : t ≤ A.P.q) (h : u ≤ A.P.q+1)
    (n : (A.leg a t).visits z) (m : (A.P.turnPath u).visits z) :
    (u = t ∧ z = (A.leg a t).start) ∨ (u = t+1 ∧ z = (A.leg a t).finish) := by
  have y := A.P.nearLead h m
  have p := A.P.byTurn h m
  rw [(A.legEnds a g).1,(A.legEnds a g).2]
  rcases A.legHigh a g n y with k|k
  · have e := A.P.uniqueZone h (g.trans (Nat.le_succ _)) p (A.P.byOuter y k)
    subst u
    exact Or.inl ⟨rfl,A.P.onlyOuter h m k⟩
  have e := A.P.uniqueZone h (Nat.succ_le_succ g) p (A.P.byInner y k)
  subst u
  exact Or.inr ⟨rfl,A.P.onlyInner h m k⟩

theorem turnSupply (h : t ≤ A.P.q+1) (m : (A.P.turnPath t).visits z) (i : Fin A.P.N)
    (n : (A.supplyRun a i).visits z) : False := by
  have := (A.supplyBox a i n).2.2.1
  have := (A.P.turnBox h m).2.2.1
  have := A.P.threshold
  omega

end Single
end TriAPX.Patch
