module
public import TriAPX.FootOrder

/-! On either approach a row rises at most one step. In the central
strip use strict vertical order at each abscissa, even on the legs. -/
@[expose] public section
namespace TriAPX.Patch.Across
variable {l r y : ℤ} (X : Across y l r) {z : Site}

theorem firstSite (h : z.1 = l) (k : z.2 = y) : X.path.visits z :=
  ⟨0,le_rfl,X.path.nonneg,X.start.trans (Prod.ext h k).symm⟩

theorem lastSite (h : z.1 = r) (k : z.2 = y) : X.path.visits z :=
  ⟨_,X.path.nonneg,le_rfl,X.finish.trans (Prod.ext h k).symm⟩

end TriAPX.Patch.Across

namespace TriAPX.Patch.Single
open Dimensions
variable {A : Single} {a : Assignment A.v} {B C : A.P.Program A.C} {z : Site}

theorem stripHeight (r : A.P.Lane) (h : (A.strip a r).path.visits z) :
    A.P.height r.i ≤ z.2 ∧ z.2 < -1 := by
  have t := A.P.rowHeights (r.valid.2.trans (Nat.le_succ _))
  have := A.P.layerFit
  have := A.P.room
  rcases A.stripSites a r h with ⟨e,_⟩|⟨j,_,_,p⟩
  · omega
  obtain ⟨_,b,y⟩ := (A.window a r j).range ((A.plug a r j).zone p)
  have := A.P.bandSize
  have := A.P.D.scales
  exact ⟨b,by split at y <;> omega⟩

namespace Assigned
variable (D : A.Assigned a B)

theorem bodyCases (m : D.body.path.visits z) :
    (0 ≤ z.1 ∧ z.1 ≤ A.P.Z ∧ (A.strip a B.r).path.visits z) ∨
    ((z.1 < 0 ∨ A.P.Z < z.1) ∧ A.P.height B.r.i ≤ z.2 ∧ z.2 ≤ A.P.height B.r.i+1) := by
  have := A.P.room
  rw [body,Across.joinSites,Across.joinSites] at m
  rcases m with (u|u)|u
  · have g := D.choice.starts u
    rcases g.2.1.eq_or_lt with e|e
    · exact Or.inl ⟨e.ge,e.le.trans (A.strip a B.r).ordered,
        (A.strip a B.r).firstSite e (by omega)⟩
    exact Or.inr ⟨Or.inl e,by omega,by omega⟩
  · have g := (A.strip a B.r).sites u
    exact Or.inl ⟨g.1,g.2.1,u⟩
  have g := D.choice.ends u
  rcases g.1.eq_or_lt with e|e
  · exact Or.inl ⟨(A.strip a B.r).ordered.trans e.le,e.ge,
      (A.strip a B.r).lastSite e.symm (by omega)⟩
  exact Or.inr ⟨Or.inr e,by omega,by omega⟩

theorem bodyHeight (m : D.body.path.visits z) :
    A.P.height B.r.i ≤ z.2 ∧ z.2 < -1 := by
  rcases D.bodyCases m with ⟨_,_,s⟩|⟨_,l,u⟩
  · exact stripHeight B.r s
  have := (A.P.rowHeights (B.r.valid.2.trans (Nat.le_succ _))).1
  have := A.P.layerFit
  have := A.P.room
  omega

theorem bodySupply (m : D.body.path.visits z) (i : Fin A.P.N) :
    ¬(A.supplyRun a i).visits z := by
  rcases D.bodyCases m with ⟨_,_,s⟩|⟨_,_,u⟩
  · exact A.stripSupply a s i
  have := (A.P.rowHeights (B.r.valid.2.trans (Nat.le_succ _))).1
  have := A.P.layerFit
  exact A.clearLow a i (by omega)

theorem laterBody (E : A.Assigned a C) (lt : B.r.i < C.r.i)
    (m : D.walk.path.visits z) (n : E.body.path.visits z) : False := by
  have t : A.P.height C.r.i+1 < A.P.height B.r.i := by
    have := A.P.layerFit
    have := (A.P.stacked lt).1
    omega
  rcases E.bodyCases n with ⟨l,r,p⟩|⟨_,_,u⟩
  · have := B.r.baseRoom
    have := A.P.room
    rcases D.walk.parts m with h|h|h
    · have e : z.1 = B.r.left := (D.walk.downSites h).1
      omega
    · rcases D.bodyCases h with ⟨_,_,q⟩|⟨b,_⟩
      · exact (A.stripAbove a lt rfl q p).false
      omega
    have e : B.r.foot ≤ z.1 := (D.walk.diagonal h).2.2.2.1
    omega
  have k : A.P.height B.r.i ≤ z.2 := by
    rcases D.walk.parts m with h|h|h
    · exact (D.walk.downSites h).2.1
    · exact (D.bodyHeight h).1
    exact (D.walk.diagonal h).2.1
  omega

end Assigned
end TriAPX.Patch.Single
